"""Replay player inputs against the local CLANNAD Steam Chinese executable."""

import argparse
from contextlib import ExitStack, contextmanager
from copy import deepcopy
from dataclasses import dataclass, field
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import platform
import re
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1] / "out/native-probe"
EXE = "SiglusEngine_Steam.exe"
HASHES = {
    EXE: "116a1b6ab5902bb6dc49e25086b1ef6f07d941dbb090b497fb7a158e997dea2d",
    "SceneZH.pck": "65fe798ef89a8b019556b2cf87301355a97bb68aa9e1d9cfda42a8dd09b55e3a",
    "GameexeZH.dat": "9600ad98b166126a6867a755f26f3f1ba7f570194d9fb7e4b0c7e9f7e311cb3f",
    "dat/NotoSansMonoCJKsc-Regular.otf": "2b1dbdc50df666a00c50ecd77377e2394c6babd35a71e37505ab411ff55c7906",
}

class PlayerArguments(argparse.ArgumentParser):
    def convert_arg_line_to_args(self, line):
        # One run per line. Project IDs, SDK request names and button indices
        # contain no whitespace. Supply the installation directory separately.
        return line.partition("#")[0].split()


class SessionError(Exception):
    def __init__(self, message, **details):
        super().__init__(message)
        self.details = details


class InputError(SessionError):
    """Player input validation error before any command is sent to the engine."""


def check_assets(root):
    for relative, expected in HASHES.items():
        with (root / relative).open("rb") as src:
            if file_digest(src, "sha256").hexdigest() != expected:
                raise SessionError(f"Expected Steam build 6751983, mismatched {relative}")


def host_dir():
    """Keep the running binaries separate from other builds on this PC."""
    variant = os.getenv("SIGLUS_BUILD", "")
    if variant and not re.fullmatch(r"[A-Za-z0-9_-]+", variant):
        raise SessionError("Expected a single local build name in SIGLUS_BUILD")
    return OUT/variant


def host_target():
    cpu = platform.machine().lower()
    cpu = {"amd64": "x86_64", "arm64": "aarch64"}.get(cpu, cpu)
    os_name = {"win32": "windows-gnu", "linux": "linux-musl", "darwin": "macos"}.get(sys.platform)
    if not os_name or cpu not in ("aarch64", "x86_64"):
        raise SessionError(f"Unsupported build target {cpu} {sys.platform}")
    return f"{cpu}-{os_name}"


def native_host():
    return host_dir() / host_target() / ("siglus.exe" if sys.platform == "win32" else "siglus")


@dataclass(frozen=True)
class Play:
    name: str
    actions: list
    title: int = 1
    expect: str | None = None


def read_plays(args):
    if args.guide and args.choices:
        raise SessionError("Use either numbered choices or --guide")
    if args.interactive and (args.choices or (args.guide and not getattr(args, "until", None))):
        raise SessionError("--interactive reads player choices from stdin (combine --guide with --until to hand off at a menu)")
    manual_runs = len(args.title) if args.interactive and args.title else 1
    names = args.guide or ["manual"] * manual_runs
    if args.expect and len(args.expect) != len(names):
        raise SessionError("Provide one --expect per run, or omit all expectations")
    if args.title and len(args.title) != len(names):
        raise SessionError("Provide one --title per run, or omit all title positions")
    actions = [args.choices] * manual_runs
    if args.guide:
        # The guide player completes its work before the engine starts.
        until = getattr(args, "until", None)
        cmd = ["node", HERE / "guide.ts", "--lang", getattr(args, "lang", "zh"),
               *(["--until", until] if until else []), *names]
        raw = subprocess.check_output(cmd, cwd=HERE.parents[1])
        actions = json.loads(raw)
        if len(actions) != len(names) or not all(
            isinstance(a, list) and (a or (until and i == len(actions) - 1))
            for i, a in enumerate(actions)
        ):
            raise SessionError("Missing guide inputs")
    return [Play(name, actions[i], args.title[i] if args.title else 1,
                 args.expect[i] if args.expect else None)
            for i, name in enumerate(names)]


@dataclass(frozen=True)
class Emitter:
    json: bool = False
    summary: bool = False
    lang: str = "zh"

    def __call__(self, event, **values):
        if self.summary and event in ("frame", "title", "menu", "prompt", "choose", "guide", "scene", "pick"):
            return
        if self.json:
            print(json.dumps(dict(event=event, **values), ensure_ascii=False), flush=True)
        elif event == "history":
            who = values.get("speaker")
            place = values.get("sceneName", values["scene"])
            fallback = " [zh]" if self.lang != values["textLang"] else ""
            print(f"  [{place}:{values['line']}]{fallback} {who + ': ' if who else ''}{values['text']}", flush=True)
        elif event == "menu":
            print("menu", *(f"{k}={v}" for k, v in values.items() if k not in ("options", "prompt")))
            if values.get("prompt"):
                print(f"  prompt: {values['prompt']}")
            for i, item in enumerate(values["options"], 1):
                fallback = " [zh]" if item.get("textLang") == "zh" else ""
                print(f"option {i} enabled={int(item['enabled'])}{fallback} {item['text']}")
            sys.stdout.flush()
        elif event == "frame":
            print(" ".join(f"{k}={v}" for k, v in values.items()), flush=True)
        else:
            print(event, *(f"{k}={v}" for k, v in values.items()), flush=True)


FLOW_WATCH = (
    "G:0", *(f"G:{i}" for i in range(1, 14)),
    "G:22", "G:32", "G:33", "G:34", "G:35", "G:43", "G:55", "G:117", "G:118", "F:613",
)


def blank_image(width, height, count, left, span):
    # Type 2 G00. All cuts share one opaque tile. Flag bytes mark literal runs.
    tile = struct.pack("<5H82x", left, 0, 1, span, height) + b"\xff" * (4 * span * height)
    cut = struct.pack("<HH8I80x", 1, 1, left, 0, span, height, 0, 0, width, height) + tile
    raw = struct.pack("<I", count) + struct.pack("<II", 4 + 8 * count, len(cut)) * count + cut
    packed = b"".join(b"\xff" + raw[i:i+8] for i in range(0, len(raw), 8))
    header = struct.pack("<BHHI", 2, width, height, count)
    bounds = struct.pack("<6I", 0, 0, width-1, height-1, 0, 0)
    return header + bounds * count + struct.pack("<II", len(packed)+8, len(raw)) + packed


def write_placeholders(media):
    # Cursors must be 32x32. Title hit testing uses the trimmed cut bounds
    # of STT_MI00 through STT_MI70, including the locked/unlocked third slot.
    (media / "blank.g00").write_bytes(blank_image(32, 32, 1, 0, 32))
    # A one-cut button loses its hit box when the dialog enters the hover state.
    (media / "dialog.g00").write_bytes(blank_image(140, 40, 5, 0, 140))
    buttons = [(56, 224), (112, 120), (24, 296), (72, 192), (40, 264), (88, 160), (96, 144), (112, 112)]
    for index, (left, span) in enumerate(buttons):
        (media / f"stt_mi{index}0.g00").write_bytes(blank_image(342, 46, 5, left, span))

    header = struct.pack("<4I6s4I", 10000, 10000, 10100, 6, b"blank", 20000, 1, 30000, 1)
    frame = struct.pack("<13I", 30100, 0, 30101, 0, 30102, 0, 30103, 16, 30104, 255, 30105, 0, 999999)
    (media / "blank.gan").write_bytes(header + frame)

    # Uncompressed stereo NWA. Leave room for the script's BGM loop offsets.
    with (media / "silent.nwa").open("wb") as sound:
        size = 44100 * 4 * 504
        sound.write(struct.pack("<hh10i", 2, 16, 44100, -1, 0, 0, size, 0, size//2, 0, 0, 0))
        sound.truncate(44 + size)


@contextmanager
def engine(root, reference, trace, media_check=False, *, epoch, prompt=False, watch=(), instructions=None, dispatch=False,
           census=False, checkpoints=False, scene_names=False, load_state=None, history=False):
    if reference and sys.platform != "win32":
        raise SessionError("The native x86 reference requires Windows")
    with ExitStack() as stack:
        if reference:
            host = host_dir() / "dispatch_probe.exe"
        else:
            host = native_host()
        if not host.is_file():
            raise SessionError(f"Build the local host first, missing {host}")
        if reference:
            profile = stack.enter_context(tempfile.TemporaryDirectory(prefix="siglus-session-", dir=OUT))
            params = [root / EXE, "scene", profile]
        else:
            # Stay relative inside the installation. Windows narrow argv and
            # fopen cannot represent all characters in a Steam library path.
            params = [EXE, "."]
        env = dict(os.environ, SIGLUS_EPOCH=str(epoch), SIGLUS_WATCH=",".join(watch))
        env.pop("SIGLUS_MEDIA_DIR", None)
        if not reference and not media_check and not any(
            entry.name.lower() in {"g00", "gan", "bgm", "koe", "mov", "wav"} for entry in root.iterdir()
        ):
            media = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="siglus-media-")))
            write_placeholders(media)
            env["SIGLUS_MEDIA_DIR"] = str(media)
        if instructions:
            env["SIGLUS_INSTRUCTIONS"] = instructions
        else:
            env.pop("SIGLUS_INSTRUCTIONS", None)
        if load_state:
            env["SIGLUS_LOAD_STATE"] = str(Path(load_state).resolve())
        else:
            env.pop("SIGLUS_LOAD_STATE", None)
        for key, value in [("SIGLUS_TRACE", trace), ("SIGLUS_DISPATCH", dispatch), ("SIGLUS_PROMPT", prompt),
                           ("SIGLUS_CENSUS", census), ("SIGLUS_CHECKPOINTS", checkpoints), ("SIGLUS_HISTORY", history),
                           ("SIGLUS_SCENE_NAMES", scene_names), ("SIGLUS_MEDIA_CHECK", media_check)]:
            if value:
                env[key] = "1"
            else:
                env.pop(key, None)
        process = stack.enter_context(subprocess.Popen(
            [host, *params], cwd=root, env=env, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, text=True, encoding="utf-8"))
        try:
            yield process
            if not process.stdin.closed:
                process.stdin.close()
            # A clean exit is required even after a final title or menu.
            code = process.wait(timeout=20)
            if code:
                raise SessionError(f"{host.name} stopped with code {code:#x}")
        finally:
            if process.poll() is None:
                process.kill()


EVENTS = ("schedule ", "schedule-end ", "literal ", "literal-end ", "logical ", "logical-end ", "checkpoint ", "scene-name ", "site ", "interval ", "instruction ", "frame=", "variable ", "prompt ", "title ", "title-ready", "title-click ", "menu ", "option ", "choose ",
          "achievement-request ", "movie-", "return-", "awaiting choice", "history ", "history-end", "japanese ")


def events(process):
    for raw in process.stdout:
        line = raw.rstrip("\r\n")
        if line.startswith(EVENTS):
            yield line
    code = process.wait(timeout=20)
    if code:
        raise SessionError(f"{Path(process.args[0]).name} stopped with code {code:#x}")


def instruction_range(value):
    if value == "banks":
        return value
    span = re.fullmatch(r"([0-9]+):([0-9]+)-([0-9]+)", value)
    if not span or int(span[2]) > int(span[3]) or max(map(int, span.groups())) > 0xffffffff:
        raise argparse.ArgumentTypeError("Expected banks or a scene and ascending line range")
    return value


def observations(rows, record):
    """Separate diagnostics only after the optional live comparison."""
    for row in rows:
        if row.startswith("instruction "):
            record(row)
        else:
            yield row


def compare_events(primary, reference):
    from itertools import zip_longest
    last = "startup"
    for actual, expected in zip_longest(primary, reference):
        if actual != expected:
            if actual and expected and ((actual.startswith("frame=") and expected.startswith("frame=")) or
                                        (actual.startswith("schedule ") and expected.startswith("schedule "))):
                a, b = fields(actual), fields(expected)
                changed = {k: [b.get(k), a.get(k)] for k in a.keys() | b.keys() if a.get(k) != b.get(k)}
                kind = "Schedule at frame" if actual.startswith("schedule ") else "Frame"
                raise SessionError(f"{kind} {a.get('frame')} differs [x86, native] {changed}")
            raise SessionError(f"After {last}, x86 emitted {expected!r}, native emitted {actual!r}")
        if actual.startswith("frame="):
            last = actual.split(" ", 1)[0]
        yield actual


# A portable witness contains one SHA-256 per emitted engine record, in
# order. It contains no script, menu, runtime snapshot or player input.
# The native host still has to execute every frame and accept every click.
REFERENCE_HEADER = struct.Struct("<8sIBI")
REFERENCE_WATCH_LEN = struct.Struct("<H")
REFERENCE_MAGIC_V1 = b"SL6751v1"
REFERENCE_MAGIC = b"SL6751v2"
WATCH_PATTERN = re.compile(r"[A-JXZ]:[0-9]+")


def reference_header(source, epoch, prompt, dispatch=False):
    data = source.read(REFERENCE_HEADER.size)
    if len(data) != REFERENCE_HEADER.size:
        raise SessionError("Incomplete x86 reference header")
    magic, recorded, flags, count = REFERENCE_HEADER.unpack(data)
    if magic not in (REFERENCE_MAGIC_V1, REFERENCE_MAGIC) or flags & ~3 or not count:
        raise SessionError("Unknown or empty x86 reference")
    if epoch is not None and epoch != recorded:
        raise SessionError(f"Reference epoch is {recorded}, requested {epoch}")
    if bool(flags & 2) != dispatch:
        raise SessionError("Use the same --dispatch setting as the x86 reference")
    if bool(flags & 1) != prompt:
        raise SessionError("Use the same prompt setting as the x86 reference")
    watch = None
    if magic == REFERENCE_MAGIC:
        raw_len = source.read(REFERENCE_WATCH_LEN.size)
        if len(raw_len) != REFERENCE_WATCH_LEN.size:
            raise SessionError("Incomplete x86 reference watch header")
        (watch_len,) = REFERENCE_WATCH_LEN.unpack(raw_len)
        raw_watch = source.read(watch_len)
        if len(raw_watch) != watch_len:
            raise SessionError("Incomplete x86 reference watch list")
        text = raw_watch.decode("ascii") if raw_watch else ""
        watch = tuple(text.split(",")) if text else ()
        if any(not WATCH_PATTERN.fullmatch(item) for item in watch):
            raise SessionError("Invalid variable entry in x86 reference watch list")
    return recorded, count, watch


def record_events(stream, output):
    for row in stream:
        output.extend(sha256(row.encode()).digest())
        yield row


def check_events(stream, source, count):
    frame = "startup"
    seen = 0
    for row in stream:
        if row.startswith("frame="):
            frame = row.split(" ", 1)[0]
        seen += 1
        expected = source.read(32)
        if len(expected) != 32 or seen > count:
            raise SessionError(f"Missing x86 reference record #{seen} at {frame}")
        if sha256(row.encode()).digest() != expected:
            raise SessionError(f"x86 reference differs at {frame}, record #{seen} ({row.split()[0]})")
        yield row
    if seen != count or source.read(1):
        raise SessionError(f"Reference length differs after {frame}, compared {seen}/{count} records")


def write_reference(path, epoch, prompt, digests, dispatch=False, watch=()):
    if not digests or len(digests) % 32:
        raise SessionError("No complete engine records to write")
    if any(not WATCH_PATTERN.fullmatch(item) for item in watch):
        raise SessionError("Invalid variable entry in reference watch list")
    encoded_watch = ",".join(watch).encode("ascii")
    if len(encoded_watch) > 0xffff:
        raise SessionError("Reference watch list is too long")
    with path.open("xb") as dest:
        flags = int(prompt) | (int(dispatch) << 1)
        dest.write(REFERENCE_HEADER.pack(REFERENCE_MAGIC, epoch, flags, len(digests)//32))
        dest.write(REFERENCE_WATCH_LEN.pack(len(encoded_watch)))
        dest.write(encoded_watch)
        dest.write(digests)


def fields(line):
    values = {}
    for item in line.split():
        if "=" in item:
            k, v = item.split("=", 1)
            values[k] = int(v) if re.fullmatch("-?[0-9]+", v) and len(v) < 16 else v
    return values


def story_entries(buttons):
    # IDs change on title returns. At the measured resolution the third
    # registered button can be a different control when After Story is locked.
    boxes = [b[b.index("("):] for b in buttons]
    if not boxes or boxes[0] != "(896,410,1120,456)":
        raise SessionError(f"Unrecognized story title {boxes}")
    return (1, 3) if len(boxes) >= 3 and boxes[2] == "(864,518,1160,564)" else (1,)


def parse_menu(line, stream):
    menu = fields(line)
    options = []
    for index in range(1, menu["count"] + 1):
        row = next(stream, "")
        match = re.fullmatch(r"option (\d+) enabled=([01]) (.*)", row)
        if not match or int(match[1]) != index:
            raise SessionError(f"Invalid menu row {row!r}")
        options.append(dict(enabled=match[2] == "1", text=match[3]))
    if not options:
        raise SessionError("Empty menu")
    return {**menu, "options": options}


def english_choice(root, sites, item):
    """Check the same literal and select_s bindings as verify-steam-choice-text.ts."""
    scene = item["scene"][4:-3]
    serial, index = item["serial"], item["index"]

    def line_at(scene, number):
        lines = (root / "english" / f"SEEN{scene}.org").read_text(encoding="utf-8-sig").splitlines()
        return lines[number-1].lstrip() if 0 < number <= len(lines) else ""

    def quoted(line, index):
        values = re.findall(r"'((?:\\.|[^'\\])*)'", line)
        return re.sub(r"\\(['\\])", r"\1", values[index]) if index < len(values) else ""

    dynamic = sites["dynamic"].get(scene)
    if dynamic and dynamic[0] == item["line"]:
        menu = line_at(scene, dynamic[1])
        if not menu.startswith("select_s(") or index >= len(dynamic[2]) or dynamic[2][index][0] != serial:
            raise SessionError(f"Invalid English panel site for {serial}")
        label = quoted(menu, index)
        definition = dynamic[2][index][1]
        if definition is not None:
            variable = re.fullmatch(r"\\s\{(strS\[\d+\])\}", label)
            source = line_at("9070", definition)
            label = quoted(source, 0) if variable and source.startswith(variable[1] + " = ") else ""
    else:
        site = sites["literal"].get(serial)
        menu = line_at(scene, site[1]) if site and site[0] == scene else ""
        label = quoted(menu, site[2]) if menu.startswith("select(") else ""
    if not label or label.split() != item["text"].split():
        raise SessionError(f"English choice mismatch at {scene}:{item['line']} serial {serial}")
    return label


def label_matches(menu, text, labels):
    if text in labels:
        return True
    # Only the separately registered panel appends live ranks. Both hosts
    # retain and compare the unmodified label, including its rank.
    level = menu.get("panel") == 1 and re.fullmatch(r"(.+) (?:Lv[0-9]+|Master)", text)
    return bool(level and level[1] in labels)


def choose(action, menu, step):
    options = menu["options"]
    if isinstance(action, dict):
        key = "zh" if "choice" in action else "text"
        matches = [i for i, item in enumerate(options, 1)
                   if item["enabled"] and label_matches(menu, item.get(key, item["text"]), action["labels"])]
        if len(matches) != 1:
            raise SessionError(f"Guide choice #{step} {action!r} has {len(matches)} enabled matches "
                               f"at scene {menu['scene']} line {menu['line']} {options}")
        return matches[0]
    if type(action) is not int or not 1 <= action <= len(options) or not options[action-1]["enabled"]:
        raise SessionError(f"Invalid or disabled choice #{step} {action!r}")
    return action


def assertions(play):
    if play.expect is None:
        return
    for term in play.expect.split("+"):
        yield term, variable_assertion(term)


def variable_assertion(expected):
    if re.fullmatch(r"ach_[a-zA-Z0-9_]+", expected):
        return None
    match = re.fullmatch(r"([A-JXZ]):(0|[1-9][0-9]*)=(-?[0-9]+)", expected)
    if not match or not -(1 << 31) <= int(match[3]) < 1 << 31:
        raise SessionError("Expected an achievement request name or BANK:INDEX=VALUE")
    return f"{match[1]}:{match[2]}", int(match[3])


def finish(play, used, requests, before, current, manual=False):
    if not manual and used != len(play.actions):
        raise SessionError(f"{play.name} returned to title after {used}/{len(play.actions)} inputs")
    for term, assertion in assertions(play):
        if assertion:
            key, goal = assertion
            if key not in before or before[key] == goal or current.get(key) != goal:
                raise SessionError(f"{play.name} expected a transition to {term}, observed "
                                   f"{before.get(key)} -> {current.get(key)} at title")
        elif term not in requests:
            raise SessionError(f"{play.name} expected {term}, observed {requests}")
    return "verified" if play.expect else "returned-to-title"


@dataclass
class Cursor:
    """Player state rewound at a menu. Trace totals cover all branches."""
    run: int = 0
    used: int = 0
    inputs: int = 0
    play: Play | None = None
    requests: list = field(default_factory=list)
    before: dict = field(default_factory=dict)
    variables: dict = field(default_factory=dict)
    last_scene: int | None = None
    last_frame: int | None = None
    menu: dict | None = None
    prompt_info: dict | None = None
    anchor: int = 0
    after_click: bool = False
    next_frame: int | None = None


class Driver:
    """Supply only title and menu input. Never feed observations back as state."""

    def __init__(self, stream, send, plays, args, emit, witnessed):
        self.args = args
        self.send = send
        self.plays = plays
        self.emit = emit
        self.cursor = Cursor()
        self.lines = self.counted(stream)
        self.traced = self.args.compare or self.args.trace or self.args.dispatch or witnessed
        self.flow = bool(getattr(self.args, "flow", False))
        self.lang = getattr(args, "lang", "zh")
        self.history_size = getattr(args, "history", None)
        self.english_dir = getattr(args, "english_dir", None)
        if self.english_dir:
            sites = HERE.parents[1] / "scripts/web/steam-audit/english-choice-sites.json"
            self.sites = json.loads(sites.read_bytes())
        if self.lang != "zh":
            self.catalog = json.loads(subprocess.check_output(["node", HERE / "guide.ts", "--lang", self.lang, "--catalog"]))
        self.save_state = getattr(self.args, "save_state", None)
        self.load_state = getattr(self.args, "load_state", None)
        self.until = getattr(self.args, "until", None)
        self.handed_off = False
        self.checkpoints_on = bool(getattr(self.args, "checkpoints", False))
        self.fetches = 0
        self.digest = sha256()
        self.records = self.frames = 0
        self.pending_title = None
        self.pending_prompt = None
        self.names = {}
        self.saved_stack = []
        self.closed = False
        self.terminal = None

    def counted(self, stream):
        for raw in stream:
            self.digest.update((raw+"\n").encode())
            self.records += 1
            yield raw

    def coverage(self):
        return dict(records=self.records, tracedFrames=self.frames if self.traced else 0,
                    tracedFetches=self.fetches, sha256=self.digest.hexdigest(),
                    compared=bool(self.args.compare or getattr(self.args, "check_reference", None)))

    def scene_extra(self, scene_id):
        name = self.names.get(scene_id)
        return dict(sceneName=name) if name else {}

    def checkpoint_cmd(self, cmd):
        self.send(cmd)
        ack = next(self.lines, None)
        verb = cmd.split(" ", 1)[0]
        if not ack or not ack.startswith(f"checkpoint {verb} "):
            raise SessionError(f"Expected checkpoint acknowledgement for {verb!r}, got {ack!r}")
        return fields(ack)

    def save_file(self, target):
        path = Path(target).resolve()
        path.parent.mkdir(parents=True, exist_ok=True)
        info = self.checkpoint_cmd(f"save-file {path}")
        self.emit("checkpoint", action="save-file", path=str(target), **info)

    def close(self):
        if self.history_size and self.terminal == "awaiting-choice":
            self.history(self.history_size)
        if self.save_state:
            self.save_file(self.save_state)
        self.send(None)
        self.closed = True

    def frame(self, line):
        value = fields(line)
        if self.traced:
            expected = self.cursor.next_frame
            if expected is None:
                expected = value["frame"] if self.load_state else 0
            if value["frame"] != expected or "stack" not in value:
                raise SessionError(f"Missing traced frame {expected}")
            self.cursor.next_frame = expected + 1
        if self.args.dispatch:
            if "fetches" not in value or "dispatch" not in value:
                raise SessionError(f"Missing dispatcher trace at frame {self.frames}")
            self.fetches += value["fetches"]
        self.frames += 1
        self.cursor.last_frame = value["frame"]
        changed = value["scene"] not in (0, 1) and value["scene"] != self.cursor.last_scene
        if self.flow:
            if changed:
                self.emit("scene", frame=value["frame"], scene=value["scene"],
                          **self.scene_extra(value["scene"]), line=value["line"])
        elif self.args.trace or self.cursor.after_click or changed:
            self.emit("frame", **value if self.args.trace else {k: v for k, v in value.items() if len(str(v)) < 16})
        if value["scene"] not in (0, 1):
            self.cursor.last_scene = value["scene"]
        if value["state"] != 14:
            self.cursor.after_click = False

    def variable(self, line):
        variable = fields(line)
        if self.load_state and self.cursor.last_frame is None:
            self.cursor.last_frame = variable["frame"]
        key = f"{variable['bank']}:{variable['index']}"
        previous = self.cursor.variables.get(key)
        self.cursor.variables[key] = variable["value"]
        if self.flow:
            if previous is not None and previous != variable["value"]:
                self.emit("variable", **variable, **self.scene_extra(variable["scene"]), previous=previous)
        else:
            self.emit("variable", **variable)

    def title(self, line):
        self.cursor.anchor = 0
        self.pending_title = dict(fields(line), buttons=line.split()[6:])
        if self.flow:
            try:
                entries = list(story_entries(self.pending_title["buttons"]))
                after_story = 3 in entries
            except SessionError:
                entries, after_story = [], False
            self.emit("title", step=self.pending_title["step"], entries=entries,
                 afterStory=after_story, orbs=self.cursor.variables.get("G:0"))
        else:
            self.emit("title", **self.pending_title)

    def title_ready(self):
        cur = self.cursor
        if not self.pending_title or not self.pending_title.get("count") or (cur.last_frame is None and not self.load_state):
            raise SessionError("Title is not actionable")
        # Sparse output omits idle frames. The title event records the
        # actual instant it became actionable after the input debounce.
        if self.traced and cur.last_frame is not None and self.pending_title["step"] != cur.last_frame:
            raise SessionError("Title does not match the current traced frame")
        cur.last_frame = self.pending_title["step"]
        if cur.play:
            if self.until and cur.run == len(self.plays) and not self.handed_off:
                raise SessionError(f"Reached title before --until target {self.until}")
            self.terminal = finish(cur.play, cur.used, cur.requests, cur.before, cur.variables,
                                   self.args.interactive and (not self.args.guide or self.handed_off))
            if self.history_size:
                self.history(self.history_size)
            self.emit("route", run=cur.run, name=cur.play.name, status=self.terminal, inputs=cur.used,
                      requests=cur.requests, frame=self.pending_title["step"], expected=cur.play.expect)
        if cur.run == len(self.plays):
            if self.args.interactive and (self.saved_stack or self.history_size):
                return self.interactive_title()
            self.close()
            return
        cur.play = self.plays[cur.run]
        cur.run += 1
        if not 1 <= cur.play.title <= self.pending_title["count"]:
            raise SessionError(f"Title button {cur.play.title} is absent")
        if (self.args.guide or cur.play.expect) and cur.play.title not in story_entries(self.pending_title["buttons"]):
            raise SessionError("Requested story entry is absent from the live title",
                               run=cur.run, name=cur.play.name, step=0, action=cur.play.title,
                               title=self.pending_title, prefix=self.coverage())
        self.pending_title = self.terminal = None
        cur.used = 0
        cur.requests = []
        cur.before = cur.variables.copy()
        self.emit("start", run=cur.run, name=cur.play.name, title=cur.play.title)
        self.send(cur.play.title)

    def read_history(self, count):
        self.send(f"history {count}" + (f" ja {self.cursor.anchor}" if self.lang == "ja" else ""))
        result = []
        for row in self.lines:
            if row == "history-end":
                return result
            match = re.fullmatch(r"history (\d+) (\d+) ([^\t]*)\t([^\t]+)\t([^\t]*)", row)
            if not match or len(result) >= count:
                raise SessionError("Invalid history response")
            scene, line, speaker, zh, ja = match.groups()
            item = dict(scene=int(scene), line=int(line), text=(ja or zh).replace("\a", " "), textLang="ja" if ja else "zh")
            if ja:
                item["zh"] = zh
            if speaker:
                item["speaker"] = speaker
            if self.flow:
                item.update(self.scene_extra(int(scene)))
            result.append(item)
        raise SessionError("Incomplete history response")

    def history(self, count):
        for item in self.read_history(count):
            self.emit("history", **item)

    def history_command(self, raw):
        match = re.fullmatch(r"history(?: +([0-9]{1,4}))?", raw)
        if not match or not 1 <= int(match[1] or 20) <= 1000:
            raise InputError("Expected history [1-1000]")
        self.history(int(match[1] or 20))

    def prompt(self, line):
        parts = line.split(" ", 5)
        if len(parts) != 6 or not parts[5]:
            raise SessionError("Missing live prompt")
        info = dict(**fields(" ".join(parts[1:5])), text=parts[5])
        if self.lang != "zh":
            info["textLang"] = "zh"
        if self.flow or self.lang == "ja":
            self.pending_prompt = info
        else:
            self.emit("prompt", **info)

    def localize(self, menu):
        self.cursor.anchor = 0
        if menu.get("dialog"):
            return
        scene = self.names.get(menu["scene"])
        menu["source"] = "text.dbs" if self.lang == "ja" else "SEEN" if self.english_dir else "guide"
        site = [item for item in self.catalog if item["scene"] == f"{scene}.ss" and item["line"] == menu["line"]]
        for index, option in enumerate(menu["options"]):
            zh = option["text"]
            candidates = [item for item in (site if scene else self.catalog)
                          if item["zh"] and label_matches(menu, zh, [item["zh"]])]
            if not candidates or len({item["text"] for item in candidates}) != 1:
                option["textLang"] = "zh"
                continue
            item = candidates[0]
            if self.lang == "ja":
                self.send(f"japanese {item['serial']}")
                row = next(self.lines, "")
                pair = re.fullmatch(r"japanese ([^\t]+)\t([^\t]+)", row)
                if not pair or pair[1].split() != item["zh"].split():
                    raise SessionError(f"Japanese choice alignment failed for {item['serial']}")
                label = pair[2].strip()
                if index == 0 and site and not menu.get("panel"):
                    self.cursor.anchor = int(item["serial"])
            else:
                label = english_choice(self.english_dir, self.sites, item) if self.english_dir else item["text"]
            option.update(zh=zh, text=label + zh[len(item["zh"]):], textLang=self.lang)

    def show_menu(self):
        cur = self.cursor
        menu = cur.menu
        location = dict(run=cur.run, name=cur.play.name, frame=cur.last_frame, step=cur.used+1)
        if self.flow:
            kind = "dialog" if menu.get("dialog") else "panel" if menu.get("panel") else "menu"
            extra = self.scene_extra(menu["scene"])
            if "source" in menu:
                extra["source"] = menu["source"]
            if cur.prompt_info:
                extra["prompt"] = cur.prompt_info["text"]
                if "textLang" in cur.prompt_info:
                    extra["promptLang"] = cur.prompt_info["textLang"]
            self.emit("menu", **location, kind=kind, scene=menu["scene"], **extra,
                      line=menu["line"], pc=menu["pc"], options=menu["options"])
        else:
            self.emit("menu", **location, **menu)
        return location

    def checkpoint(self, command):
        if command == "save":
            if not self.checkpoints_on:
                raise InputError("In-session checkpoints are disabled; pass --checkpoints")
        elif not self.saved_stack:
            raise InputError(f"No active checkpoint to {command}")
        info = self.checkpoint_cmd(command)
        if command == "save":
            self.saved_stack.append(deepcopy(self.cursor))
        elif command == "restore":
            self.cursor = deepcopy(self.saved_stack[-1])
        else:
            self.saved_stack.pop()
        self.emit("checkpoint", action=command, **info)

    def interactive_title(self):
        tty = sys.stdin.isatty()
        while self.saved_stack or self.history_size:
            try:
                raw = input("title> " if tty and not self.emit.json else "").strip()
            except EOFError:
                raw = ""
            if not raw:
                break
            try:
                if raw == "restore":
                    self.checkpoint("restore")
                    self.pending_title = self.terminal = None
                    return self.interactive(self.show_menu())
                if raw.split()[0] == "history":
                    self.history_command(raw)
                elif raw == "drop":
                    self.checkpoint("drop")
                elif raw.startswith("save-file "):
                    self.save_file(Path(raw[10:].strip()))
                else:
                    raise InputError(f"At final title, expected history, restore, drop, save-file, or blank line; got {raw!r}")
            except InputError as exc:
                if not tty:
                    raise
                self.emit("input-error", message=str(exc))
        self.close()

    def interactive(self, location):
        tty = sys.stdin.isatty()
        while True:
            try:
                raw = input("> " if tty and not self.emit.json else "").strip()
            except EOFError:
                raw = ""
            if not raw:
                if self.cursor.play.expect:
                    raise SessionError("Player stopped before the expected ending")
                self.terminal = "awaiting-choice"
                self.close()
                return
            try:
                if raw.split()[0] == "history":
                    self.history_command(raw)
                elif raw in ("save", "restore", "drop"):
                    self.checkpoint(raw)
                    if raw == "restore":
                        location = self.show_menu()
                elif raw.startswith("save-file "):
                    self.save_file(Path(raw[10:].strip()))
                else:
                    timed = re.fullmatch(r"(\d+)@(\d+)", raw)
                    if timed:
                        return self.pick(location, int(timed[1]), int(timed[2]))
                    return self.pick(location, int(raw) if raw.isdecimal() else {"labels": [raw]})
            except InputError as exc:
                if not tty:
                    raise
                self.emit("input-error", message=str(exc))

    def menu(self, line):
        cur = self.cursor
        if not cur.play:
            if self.load_state and cur.run < len(self.plays):
                cur.play = self.plays[cur.run]
                cur.run += 1
                cur.used = 0
                cur.requests = []
                cur.before = cur.variables.copy()
                self.emit("start", run=cur.run, name=cur.play.name, title=None, resumed=True)
            else:
                raise SessionError("Menu before title input")
        cur.menu = parse_menu(line, self.lines)
        if self.lang != "zh":
            self.localize(cur.menu)
        cur.prompt_info, self.pending_prompt = self.pending_prompt, None
        if self.lang == "ja" and cur.prompt_info:
            rows = self.read_history(1)
            info = cur.prompt_info
            if (rows and rows[0].get("zh", "").endswith(info["text"]) and
                    rows[0]["scene"] == info["scene"] and rows[0]["line"] == info["line"]):
                info.update(text=rows[0]["text"], textLang="ja")
            if not self.flow:
                self.emit("prompt", **info)
        location = self.show_menu()
        if cur.used < len(cur.play.actions):
            action = cur.play.actions[cur.used]
        elif self.args.interactive:
            if self.until and cur.run == len(self.plays):
                self.handed_off = True
            return self.interactive(location)
        elif (self.args.guide and not (self.until and cur.run == len(self.plays))) or cur.play.expect:
            raise SessionError(f"Run {cur.run} {cur.play.name} exhausted {cur.used} inputs before menu "
                               f"at scene {cur.menu['scene']} line {cur.menu['line']}, PC {cur.menu['pc']}",
                               **location, menu=cur.menu, prefix=self.coverage())
        else:
            self.terminal = "awaiting-choice"
            self.close()
            return
        self.pick(location, action)

    def pick(self, location, action, timed_delay=None):
        cur = self.cursor
        menu = cur.menu
        try:
            index = choose(action, menu, cur.used+1)
        except SessionError as exc:
            raise InputError(f"Run {cur.run} {cur.play.name}, PC {menu['pc']}: {exc}",
                             **location, action=action, menu=menu, prefix=self.coverage()) from exc
        if self.flow:
            picked = dict(step=cur.used+1, index=index, text=menu["options"][index-1]["text"])
            if isinstance(action, dict) and "choice" in action:
                picked["choice"] = action["choice"]
            if timed_delay is not None:
                picked["returnAfter"] = timed_delay
            self.emit("pick", **picked)
        elif self.args.guide and isinstance(action, dict) and "choice" in action:
            self.emit("guide", step=cur.used+1, choice=action["choice"], index=index)
        self.send(f"{index}@{timed_delay}" if timed_delay is not None else index)
        cur.used += 1
        cur.inputs += 1
        cur.after_click = True

    def run(self):
        for line in self.lines:
            if self.closed:
                if line == "awaiting choice" and self.terminal == "awaiting-choice":
                    continue
                raise SessionError(f"Unexpected event after session end {line!r}")
            if line.startswith("scene-name "):
                _, idx, name = line.split(" ", 2)
                self.names[int(idx)] = name
            elif line.startswith("frame="):
                self.frame(line)
            elif line.startswith("variable "):
                self.variable(line)
            elif line.startswith("title "):
                self.title(line)
            elif line == "title-ready":
                self.title_ready()
            elif line.startswith("prompt "):
                self.prompt(line)
            elif line.startswith("menu "):
                self.menu(line)
            elif line.startswith("achievement-request "):
                if not self.cursor.play:
                    raise SessionError("Achievement request outside a playthrough")
                event = fields(line)
                self.cursor.requests.append(event["key"])
                self.emit("achievement-request", **event, **(self.scene_extra(event["scene"]) if self.flow else {}))
            elif line.startswith("choose "):
                if not self.flow:
                    _, index, _, point = line.split()
                    self.emit("choose", index=int(index), at=point)
            elif line.startswith("movie-"):
                self.emit("movie", detail=line)
            elif line.startswith("return-"):
                self.emit("return", detail=line)
                if line.startswith("return-timeout"):
                    if self.args.interactive and self.saved_stack:
                        self.checkpoint("restore")
                        location = self.show_menu()
                        self.interactive(location)
                    else:
                        raise SessionError(f"Timed return failed: {line}")
            elif not line.startswith("title-click "):
                raise SessionError(f"Unexpected event {line!r}")
        if not self.closed or not self.terminal:
            raise SessionError(f"Engine ended before the next menu or actionable title, last frame {self.cursor.last_frame}")
        if self.args.dispatch and not self.fetches:
            raise SessionError("No instructions observed at the dispatcher")
        return dict(status=self.terminal, runs=self.cursor.run, inputs=self.cursor.inputs,
                    lastFrame=self.cursor.last_frame, **self.coverage())


def drive(stream, send, plays, args, emit=Emitter(), *, witnessed=False):
    return Driver(stream, send, plays, args, emit, witnessed).run()


def media_result(stream, trace, emit=Emitter()):
    events = []
    digest = sha256()
    frames = 0
    for row in stream:
        if not row.startswith("movie-omv "):
            events.append(row)
            continue
        pattern = rf"movie-omv frame={frames} frames=7200 duration=240000 digest=[0-9a-f]{{16}}"
        if not re.fullmatch(pattern, row):
            raise SessionError(f"Expected OMV frame {frames}, got {row}")
        frames += 1
        digest.update((row+"\n").encode())
        if trace:
            emit("movie", detail=row)
    if frames != 7200:
        raise SessionError(f"Expected 7200 OMV frames, got {frames}")
    if events != ["movie-marker created", "movie-state 2", "movie-length 152818", "movie-marker removed"]:
        raise SessionError(f"Unexpected WMV controller events {events}")
    return dict(status="media-tested", events=events, decodedFrames=frames, frameSha256=digest.hexdigest())


def launch(args, emit):
    reference = args.reference or (args.record_reference is not None and not args.compare)
    if (args.compare or reference) and sys.platform != "win32":
        raise SessionError("The native x86 reference requires Windows")
    root = args.game.resolve()
    check_assets(root)
    plays = read_plays(args)
    witnessed = bool(args.record_reference or args.check_reference)
    explicit_watch = list(args.watch)
    watch = list(FLOW_WATCH) if (args.flow and not witnessed) else []
    for key in explicit_watch:
        if key not in watch:
            watch.append(key)
    assertion_watch = []
    for play in plays:
        for _, assertion in assertions(play):
            if assertion and assertion[0] not in assertion_watch:
                assertion_watch.append(assertion[0])
            if assertion and assertion[0] not in watch:
                watch.append(assertion[0])
    trace = args.compare or args.trace or args.dispatch or witnessed
    prompt = args.interactive or args.prompt or args.flow
    scene_names = bool((args.flow or getattr(args, "lang", "zh") != "zh") and not witnessed)
    history = bool(getattr(args, "history", None) or args.interactive)
    checkpoints = bool(args.checkpoints or (args.interactive and not reference and not args.compare and not witnessed))
    args.checkpoints = checkpoints
    if args.record_reference and args.record_reference.exists():
        raise SessionError(f"Reference already exists: {args.record_reference}")
    if args.load_state and not args.load_state.is_file():
        raise SessionError(f"Snapshot does not exist: {args.load_state}")
    if args.save_state and args.save_state.is_dir():
        raise SessionError(f"Snapshot path is a directory: {args.save_state}")
    digests = bytearray()
    with ExitStack() as stack:
        if args.check_reference:
            source = stack.enter_context(args.check_reference.open("rb"))
            epoch, count, recorded_watch = reference_header(source, args.epoch, prompt, args.dispatch)
            if recorded_watch is not None:
                if explicit_watch and tuple(watch) != recorded_watch:
                    raise SessionError(f"Reference watch list is {list(recorded_watch)}, requested {watch}")
                missing = [key for key in assertion_watch if key not in recorded_watch]
                if missing:
                    raise SessionError(f"Expected assertions {missing} are absent from reference watch list {list(recorded_watch)}")
                watch = list(recorded_watch)
        else:
            epoch = int(time.time()) if args.epoch is None else args.epoch
        if not 0 <= epoch <= 0xffffffff:
            raise SessionError("--epoch must be a nonnegative 32-bit Unix timestamp")
        emit("clock", epoch=epoch)
        hosts = [stack.enter_context(engine(
            root, reference, trace, args.media_check, epoch=epoch,
            prompt=prompt, watch=watch, instructions=args.instructions, dispatch=args.dispatch,
            checkpoints=checkpoints, scene_names=scene_names, load_state=args.load_state, history=history))]
        stream = events(hosts[0])
        if args.compare:
            hosts.append(stack.enter_context(engine(
                root, True, True, args.media_check, epoch=epoch,
                prompt=prompt, watch=watch, instructions=args.instructions, dispatch=args.dispatch,
                checkpoints=checkpoints, scene_names=scene_names, history=history)))
            stream = compare_events(stream, events(hosts[1]))

        # Compare requested fetches live, then remove them from the frame
        # witness. This keeps one .sigref usable with any diagnostic range.
        fetch_count = 0
        fetch_digest = sha256()
        source_name = "paired" if args.compare else "x86" if reference else "native"

        def record_instruction(row):
            nonlocal fetch_count
            fetch_count += 1
            fetch_digest.update((row+"\n").encode())
            emit("instruction", source=source_name, **fields(row))

        if args.instructions:
            stream = observations(stream, record_instruction)
        if args.check_reference:
            stream = check_events(stream, source, count)
        if args.record_reference:
            stream = record_events(stream, digests)

        def send(index):
            for proc in hosts:
                if index is None:
                    proc.stdin.close()
                else:
                    proc.stdin.write(f"{index}\n")
                    proc.stdin.flush()

        if args.media_check:
            outcome = media_result(stream, args.trace, emit)
            outcome["compared"] = args.compare
        else:
            outcome = drive(stream, send, plays, args, emit, witnessed=witnessed)
    if args.instructions:
        outcome.update(instructionSource=source_name, instructionCount=fetch_count,
                       instructionSha256=fetch_digest.hexdigest())
    if args.record_reference:
        write_reference(args.record_reference, epoch, prompt, digests, args.dispatch, watch)
        outcome["recorded"] = str(args.record_reference)
    if args.check_reference:
        outcome.update(compared=True, comparison="recorded-x86")
    emit("session", **outcome)


def main():
    parser = PlayerArguments(description=__doc__, fromfile_prefix_chars="@",
                             epilog="Read a sequence of runs with @tools/siglus/school.args")
    parser.add_argument("game", type=Path, help="Path to the local CLANNAD installation")
    parser.add_argument("choices", nargs="*", type=int, help="Numbered inputs, stopping at the next menu")
    parser.add_argument("--title", type=int, action="append", help="One-based button number per run (default 1)")
    parser.add_argument("--guide", action="append", help="Walkthrough target ID, repeat for consecutive runs")
    parser.add_argument("--until", metavar="MENU_ID",
                        help="Stop the final --guide run at this exact planned menu node (for mid-route --save-state snapshots or --interactive handoff)")
    parser.add_argument("--expect", action="append", help="Require a request or a change to BANK:INDEX=VALUE by title. Join multiple requirements with +")
    parser.add_argument("--interactive", action="store_true", help="Read numbers, exact option text, or save/restore/drop/save-file commands from stdin")
    parser.add_argument("--prompt", action="store_true", help="Include the last live message line before each menu")
    parser.add_argument("--history", type=int, metavar="N", help="Show the last 1-1000 messages at stops and route returns")
    parser.add_argument("--lang", choices=("zh", "ja", "en"), default="zh")
    parser.add_argument("--english-dir", type=Path, help="Steam audit directory containing english/SEEN*.org")
    parser.add_argument("--flow", action="store_true", help="Emit concise walkthrough audit events (scenes, prompts, menus, picks, variable changes, outcomes)")
    parser.add_argument("--checkpoints", action="store_true", help="Enable in-session save/restore/drop checkpoints")
    parser.add_argument("--save-state", type=Path, help="Save a reusable native snapshot at the session's final title or menu boundary")
    parser.add_argument("--load-state", type=Path, help="Resume the native runner from a previously saved snapshot file")
    parser.add_argument("--summary", action="store_true", help="Hide frame, menu and click output during automated runs")
    parser.add_argument("--json", action="store_true", help="Emit UTF-8 JSON Lines")
    parser.add_argument("--instructions", type=instruction_range, metavar="SCENE:FROM-TO|banks",
                        help="Observe fetches in a line range or direct integer bank accesses. Use --compare to check both hosts")
    parser.add_argument("--watch", action="append", default=[], metavar="BANK:INDEX",
                        help="Report changes to a live integer variable at frame boundaries, e.g. F:0")
    parser.add_argument("--dispatch", action="store_true", help="Hash all opcode fetches and operand stacks inside every frame")
    parser.add_argument("--trace", action="store_true", help="Emit every frame with variable and stack digests")
    parser.add_argument("--epoch", type=int, help="Unix start second for the original engine clock and RNG")
    parser.add_argument("--media-check", action="store_true", help="Test the original WMP controller and OMV decoder separately")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reference", action="store_true", help="Use the loaded x86 executable on Windows")
    mode.add_argument("--compare", action="store_true", help="Compare the native port and x86 on every frame")
    parser.add_argument("--record-reference", type=Path, help="Save new x86 digests, optionally with --compare")
    mode.add_argument("--check-reference", type=Path, help="Run natively and compare against recorded x86 digests")
    args = parser.parse_args()
    if args.history is not None:
        if not 1 <= args.history <= 1000:
            parser.error("--history requires 1-1000")
        if args.summary or args.record_reference or args.check_reference or args.media_check:
            parser.error("--history is incompatible with summary, recorded references or media checks")
    if args.english_dir and args.lang != "en":
        parser.error("--english-dir requires --lang en")
    if any(not re.fullmatch(r"[A-JXZ]:[0-9]+", value) for value in args.watch):
        parser.error("--watch requires a numeric bank and a zero-based index")
    if args.check_reference and args.record_reference:
        parser.error("Choose either recording or checking an x86 reference")
    if args.instructions and args.media_check:
        parser.error("--instructions requires a script session")
    if args.instructions=="banks" and not args.dispatch:
        parser.error("--instructions banks requires --dispatch")
    if args.summary and (args.interactive or args.prompt or args.trace or args.flow):
        parser.error("--summary is incompatible with interactive, prompt, flow or frame output")
    if args.flow and args.trace:
        parser.error("--flow is incompatible with --trace")
    if args.until and not args.guide:
        parser.error("--until requires --guide")
    if args.until and args.expect:
        parser.error("--until stops at a mid-route menu and cannot be combined with --expect")
    if (args.save_state or args.load_state) and (args.reference or args.compare or args.record_reference or args.check_reference or args.media_check):
        parser.error("--save-state and --load-state are supported only in standalone native script runs")
    emit = Emitter(json=args.json, summary=args.summary, lang=args.lang)
    for channel in (sys.stdout, sys.stderr):
        channel.reconfigure(encoding="utf-8")
    if args.interactive and not sys.stdin.isatty():
        sys.stdin.reconfigure(encoding="utf-8")
    if args.media_check and (args.dispatch or args.guide or args.choices or args.expect or args.title or args.interactive):
        parser.error("The isolated media check has no player input or script dispatch")
    try:
        launch(args, emit)
    except (OSError, SessionError, subprocess.SubprocessError, ValueError) as error:
        if args.json:
            emit("error", message=str(error), **(error.details if isinstance(error, SessionError) else {}))
        else:
            print(f"Session failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
