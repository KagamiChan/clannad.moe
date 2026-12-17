"""Replay player inputs against the local CLANNAD Steam Chinese executable."""

import argparse
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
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
# Only live children that agreed to join this driver's Windows job.
batch_hosts = set()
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
    if args.interactive and (args.guide or args.choices):
        raise SessionError("--interactive reads player choices from stdin")
    manual_runs = len(args.title) if args.interactive and args.title else 1
    names = args.guide or ["manual"] * manual_runs
    if args.expect and len(args.expect) != len(names):
        raise SessionError("Provide one --expect per run, or omit all expectations")
    if args.title and len(args.title) != len(names):
        raise SessionError("Provide one --title per run, or omit all title positions")
    actions = [args.choices] * manual_runs
    if args.guide:
        # The guide player completes its work before the engine starts.
        raw = subprocess.check_output(["node", HERE / "guide.ts", *names], cwd=HERE.parents[1])
        actions = json.loads(raw)
        if len(actions) != len(names) or not all(isinstance(a, list) and a for a in actions):
            raise SessionError("Missing guide inputs")
    return [Play(name, actions[i], args.title[i] if args.title else 1,
                 args.expect[i] if args.expect else None)
            for i, name in enumerate(names)]


def emit(event, **values):
    if SUMMARY and event in ("frame", "title", "menu", "prompt", "choose", "guide", "scene", "pick"):
        return
    if OUTPUT_JSON:
        print(json.dumps(dict(event=event, **values), ensure_ascii=False), flush=True)
    elif event == "menu":
        print("menu", *(f"{k}={v}" for k, v in values.items() if k not in ("options", "prompt")))
        if values.get("prompt"):
            print(f"  prompt: {values['prompt']}")
        for i, item in enumerate(values["options"], 1):
            print(f"option {i} enabled={int(item['enabled'])} {item['text']}")
        sys.stdout.flush()
    elif event == "frame":
        print(" ".join(f"{k}={v}" for k, v in values.items()), flush=True)
    else:
        print(event, *(f"{k}={v}" for k, v in values.items()), flush=True)


FLOW_WATCH = (
    "G:0", *(f"G:{i}" for i in range(1, 14)),
    "G:22", "G:32", "G:33", "G:34", "G:35", "G:43", "G:55", "G:117", "G:118", "F:613",
)


@contextmanager
def engine(root, reference, trace, media_check=False, *, epoch, prompt=False, watch=(), instructions=None, dispatch=False,
           census=False, checkpoints=False, scene_names=False, load_state=None):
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
        if instructions:
            env["SIGLUS_INSTRUCTIONS"] = instructions
        else:
            env.pop("SIGLUS_INSTRUCTIONS", None)
        if load_state:
            env["SIGLUS_LOAD_STATE"] = str(Path(load_state).resolve())
        else:
            env.pop("SIGLUS_LOAD_STATE", None)
        for key, value in [("SIGLUS_TRACE", trace), ("SIGLUS_DISPATCH", dispatch), ("SIGLUS_PROMPT", prompt),
                           ("SIGLUS_CENSUS", census), ("SIGLUS_CHECKPOINTS", checkpoints),
                           ("SIGLUS_SCENE_NAMES", scene_names), ("SIGLUS_MEDIA_CHECK", media_check)]:
            if value:
                env[key] = "1"
            else:
                env.pop(key, None)
        process = stack.enter_context(subprocess.Popen(
            [host, *params], cwd=root, env=env, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, text=True, encoding="utf-8"))
        try:
            if "SIGLUS_BATCH_JOB" in env:
                if process.stdout.readline().strip() != "batch job joined":
                    raise SessionError(f"{host.name} did not confirm its Windows memory limit")
                batch_hosts.add(process)
                stack.callback(batch_hosts.discard, process)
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
          "achievement-request ", "movie-", "return-", "awaiting choice")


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
REFERENCE_MAGIC = b"SL6751v1"


def reference_header(source, epoch, prompt, dispatch=False):
    data = source.read(REFERENCE_HEADER.size)
    if len(data) != REFERENCE_HEADER.size:
        raise SessionError("Incomplete x86 reference header")
    magic, recorded, flags, count = REFERENCE_HEADER.unpack(data)
    if magic != REFERENCE_MAGIC or flags & ~3 or not count:
        raise SessionError("Unknown or empty x86 reference")
    if epoch is not None and epoch != recorded:
        raise SessionError(f"Reference epoch is {recorded}, requested {epoch}")
    if bool(flags & 2) != dispatch:
        raise SessionError("Use the same --dispatch setting as the x86 reference")
    if bool(flags & 1) != prompt:
        raise SessionError("Use the same prompt setting as the x86 reference")
    return recorded, count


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


def write_reference(path, epoch, prompt, digests, dispatch=False):
    if not digests or len(digests) % 32:
        raise SessionError("No complete engine records to write")
    with path.open("xb") as dest:
        flags = int(prompt) | (int(dispatch) << 1)
        dest.write(REFERENCE_HEADER.pack(REFERENCE_MAGIC, epoch, flags, len(digests)//32))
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
        matches = [i for i, item in enumerate(options, 1)
                   if item["enabled"] and label_matches(menu, item["text"], action["labels"])]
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


OUTPUT_JSON = False
SUMMARY = False

def drive(stream, send, plays, args, *, witnessed=False):
    """Supply only title and menu input. Never feed observations back as state."""
    traced = args.compare or args.trace or args.dispatch or witnessed
    flow = bool(getattr(args, "flow", False))
    save_state = getattr(args, "save_state", None)
    load_state = getattr(args, "load_state", None)
    checkpoints_on = bool(getattr(args, "checkpoints", False))
    fetches = 0
    digest = sha256()
    records = frames = run = used = inputs = 0
    frame_base = None
    pending_title = None
    pending_prompt = None
    play = None
    last_scene = None
    last_frame = None
    requests = []
    before = {}
    variables = {}
    names = {}
    saved_stack = []
    after_click = False
    closed = False
    terminal = None

    def counted():
        nonlocal records
        for raw in stream:
            digest.update((raw+"\n").encode())
            records += 1
            yield raw

    def coverage():
        return dict(records=records, tracedFrames=frames if traced else 0,
                    tracedFetches=fetches, sha256=digest.hexdigest(),
                    compared=bool(args.compare or getattr(args, "check_reference", None)))

    def scene_extra(scene_id):
        name = names.get(scene_id)
        return dict(sceneName=name) if name else {}

    def checkpoint_cmd(cmd):
        send(cmd)
        ack = next(lines, None)
        verb = cmd.split(" ", 1)[0]
        if not ack or not ack.startswith(f"checkpoint {verb} "):
            raise SessionError(f"Expected checkpoint acknowledgement for {verb!r}, got {ack!r}")
        return fields(ack)

    def maybe_save_final():
        if save_state:
            path = Path(save_state).resolve()
            path.parent.mkdir(parents=True, exist_ok=True)
            info = checkpoint_cmd(f"save-file {path}")
            emit("checkpoint", action="save-file", path=str(save_state), **info)

    lines = counted()
    for line in lines:
        if closed:
            if line == "awaiting choice" and terminal == "awaiting-choice":
                continue
            raise SessionError(f"Unexpected event after session end {line!r}")
        if line.startswith("scene-name "):
            _, idx, name = line.split(" ", 2)
            names[int(idx)] = name
        elif line.startswith("frame="):
            value = fields(line)
            if traced:
                if frame_base is None:
                    frame_base = value["frame"] if load_state else 0
                if value["frame"] != frame_base + frames or "stack" not in value:
                    raise SessionError(f"Missing traced frame {frame_base + frames}")
            if args.dispatch:
                if "fetches" not in value or "dispatch" not in value:
                    raise SessionError(f"Missing dispatcher trace at frame {frames}")
                fetches += value["fetches"]
            frames += 1
            last_frame = value["frame"]
            if flow:
                if value["scene"] not in (0, 1) and value["scene"] != last_scene:
                    emit("scene", frame=value["frame"], scene=value["scene"],
                         **scene_extra(value["scene"]), line=value["line"])
            elif args.trace or after_click or (value["scene"] not in (0, 1) and value["scene"] != last_scene):
                emit("frame", **value if args.trace else {k: v for k, v in value.items() if len(str(v)) < 16})
            if value["scene"] not in (0, 1):
                last_scene = value["scene"]
            if value["state"] != 14:
                after_click = False
        elif line.startswith("variable "):
            variable = fields(line)
            if load_state and last_frame is None:
                last_frame = variable["frame"]
            key = f"{variable['bank']}:{variable['index']}"
            previous = variables.get(key)
            variables[key] = variable["value"]
            if flow:
                if previous is not None and previous != variable["value"]:
                    emit("variable", **variable, **scene_extra(variable["scene"]), previous=previous)
            else:
                emit("variable", **variable)
        elif line.startswith("title "):
            pending_title = dict(fields(line), buttons=line.split()[6:])
            if flow:
                try:
                    entries = list(story_entries(pending_title["buttons"]))
                    after_story = 3 in entries
                except SessionError:
                    entries, after_story = [], False
                emit("title", step=pending_title["step"], entries=entries,
                     afterStory=after_story, orbs=variables.get("G:0"))
            else:
                emit("title", **pending_title)
        elif line == "title-ready":
            if not pending_title or not pending_title.get("count") or (last_frame is None and not load_state):
                raise SessionError("Title is not actionable")
            # Sparse output omits idle frames. The title event records the
            # actual instant it became actionable after the input debounce.
            if traced and last_frame is not None and pending_title["step"] != last_frame:
                raise SessionError("Title does not match the current traced frame")
            last_frame = pending_title["step"]
            if play:
                terminal = finish(play, used, requests, before, variables, args.interactive)
                emit("route", run=run, name=play.name, status=terminal, inputs=used,
                     requests=requests, frame=pending_title["step"], expected=play.expect)
            if run == len(plays):
                maybe_save_final()
                send(None)
                closed = True
                continue
            play = plays[run]
            run += 1
            if not 1 <= play.title <= pending_title["count"]:
                raise SessionError(f"Title button {play.title} is absent")
            if (args.guide or play.expect) and play.title not in story_entries(pending_title["buttons"]):
                raise SessionError("Requested story entry is absent from the live title",
                                   run=run, name=play.name, step=0, action=play.title,
                                   title=pending_title, prefix=coverage())
            pending_title = terminal = None
            used = 0
            requests = []
            before = variables.copy()
            emit("start", run=run, name=play.name, title=play.title)
            send(play.title)
        elif line.startswith("prompt "):
            parts = line.split(" ", 5)
            if len(parts) != 6 or not parts[5]:
                raise SessionError("Missing live prompt")
            info = dict(**fields(" ".join(parts[1:5])), text=parts[5])
            if flow:
                pending_prompt = info
            else:
                emit("prompt", **info)
        elif line.startswith("menu "):
            if not play:
                if load_state and run < len(plays):
                    play = plays[run]
                    run += 1
                    used = 0
                    requests = []
                    before = variables.copy()
                    emit("start", run=run, name=play.name, title=None, resumed=True)
                else:
                    raise SessionError("Menu before title input")
            menu = parse_menu(line, lines)
            prompt_info, pending_prompt = pending_prompt, None

            def emit_menu_stop():
                location = dict(run=run, name=play.name, frame=last_frame, step=used+1)
                if flow:
                    kind = "dialog" if menu.get("dialog") else "panel" if menu.get("panel") else "menu"
                    extra = scene_extra(menu["scene"])
                    if prompt_info:
                        extra["prompt"] = prompt_info["text"]
                    emit("menu", **location, kind=kind, scene=menu["scene"], **extra,
                         line=menu["line"], pc=menu["pc"], options=menu["options"])
                else:
                    emit("menu", **location, **menu)
                return location

            location = emit_menu_stop()
            timed_delay = None
            if args.interactive:
                while True:
                    try:
                        raw = input("> " if sys.stdin.isatty() and not OUTPUT_JSON else "").strip()
                    except EOFError:
                        raw = ""
                    if not raw:
                        if play.expect:
                            raise SessionError("Player stopped before the expected ending")
                        maybe_save_final()
                        send(None)
                        closed = True
                        terminal = "awaiting-choice"
                        break
                    if raw == "save":
                        if not checkpoints_on:
                            raise SessionError("In-session checkpoints are disabled; pass --checkpoints")
                        info = checkpoint_cmd("save")
                        saved_stack.append((run, used, inputs, requests.copy(), before.copy(),
                                            variables.copy(), last_scene, last_frame, menu, prompt_info))
                        emit("checkpoint", action="save", **info)
                        continue
                    if raw == "restore":
                        if not checkpoints_on or not saved_stack:
                            raise SessionError("No active checkpoint to restore")
                        info = checkpoint_cmd("restore")
                        (run, used, inputs, requests, before, variables,
                         last_scene, last_frame, menu, prompt_info) = (
                            saved_stack[-1][0], saved_stack[-1][1], saved_stack[-1][2],
                            saved_stack[-1][3].copy(), saved_stack[-1][4].copy(),
                            saved_stack[-1][5].copy(), saved_stack[-1][6],
                            saved_stack[-1][7], saved_stack[-1][8], saved_stack[-1][9],
                        )
                        emit("checkpoint", action="restore", **info)
                        location = emit_menu_stop()
                        continue
                    if raw == "drop":
                        if not checkpoints_on or not saved_stack:
                            raise SessionError("No active checkpoint to drop")
                        info = checkpoint_cmd("drop")
                        saved_stack.pop()
                        emit("checkpoint", action="drop", **info)
                        continue
                    if raw.startswith("save-file "):
                        target = Path(raw[10:].strip())
                        if not str(target):
                            raise SessionError("Expected a snapshot file path after save-file")
                        target.resolve().parent.mkdir(parents=True, exist_ok=True)
                        info = checkpoint_cmd(f"save-file {target.resolve()}")
                        emit("checkpoint", action="save-file", path=str(target), **info)
                        continue
                    timed = re.fullmatch(r"(\d+)@(\d+)", raw)
                    if timed:
                        action = int(timed[1])
                        timed_delay = int(timed[2])
                    else:
                        action = int(raw) if raw.isdecimal() else {"labels": [raw]}
                    break
                if closed:
                    continue
            elif used < len(play.actions):
                action = play.actions[used]
            elif args.guide or play.expect:
                raise SessionError(f"Run {run} {play.name} exhausted {used} inputs before menu "
                                   f"at scene {menu['scene']} line {menu['line']}, PC {menu['pc']}",
                                   **location, menu=menu, prefix=coverage())
            else:
                maybe_save_final()
                send(None)
                closed = True
                terminal = "awaiting-choice"
                continue
            try:
                index = choose(action, menu, used+1)
            except SessionError as exc:
                raise SessionError(f"Run {run} {play.name}, PC {menu['pc']}: {exc}",
                                   **location, action=action, menu=menu, prefix=coverage()) from exc
            if flow:
                picked = dict(step=used+1, index=index, text=menu["options"][index-1]["text"])
                if isinstance(action, dict) and "choice" in action:
                    picked["choice"] = action["choice"]
                if timed_delay is not None:
                    picked["returnAfter"] = timed_delay
                emit("pick", **picked)
            elif args.guide:
                emit("guide", step=used+1, choice=action["choice"], index=index)
            send(f"{index}@{timed_delay}" if timed_delay is not None else index)
            used += 1
            inputs += 1
            after_click = True
        elif line.startswith("achievement-request "):
            if not play:
                raise SessionError("Achievement request outside a playthrough")
            event = fields(line)
            requests.append(event["key"])
            emit("achievement-request", **event, **(scene_extra(event["scene"]) if flow else {}))
        elif line.startswith("choose "):
            if not flow:
                _, index, _, point = line.split()
                emit("choose", index=int(index), at=point)
        elif line.startswith("movie-"):
            emit("movie", detail=line)
        elif line.startswith("return-"):
            emit("return", detail=line)
        elif not line.startswith("title-click "):
            raise SessionError(f"Unexpected event {line!r}")
    if not closed or not terminal:
        raise SessionError(f"Engine ended before the next menu or actionable title, last frame {last_frame}")
    if args.dispatch and not fetches:
        raise SessionError("No instructions observed at the dispatcher")
    return dict(status=terminal, runs=run, inputs=inputs, lastFrame=last_frame, **coverage())


def media_result(stream, trace):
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


def launch(args):
    reference = args.reference or (args.record_reference is not None and not args.compare)
    if (args.compare or reference) and sys.platform != "win32":
        raise SessionError("The native x86 reference requires Windows")
    root = args.game.resolve()
    check_assets(root)
    plays = read_plays(args)
    witnessed = bool(args.record_reference or args.check_reference)
    if args.flow and not args.watch and not witnessed:
        args.watch.extend(FLOW_WATCH)
    for play in plays:
        for _, assertion in assertions(play):
            if assertion and assertion[0] not in args.watch:
                args.watch.append(assertion[0])
    trace = args.compare or args.trace or args.dispatch or witnessed
    prompt = args.interactive or args.prompt or args.flow
    scene_names = bool(args.flow and not witnessed)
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
            epoch, count = reference_header(source, args.epoch, prompt, args.dispatch)
        else:
            epoch = int(time.time()) if args.epoch is None else args.epoch
        if not 0 <= epoch <= 0xffffffff:
            raise SessionError("--epoch must be a nonnegative 32-bit Unix timestamp")
        emit("clock", epoch=epoch)
        hosts = [stack.enter_context(engine(
            root, reference, trace, args.media_check, epoch=epoch,
            prompt=prompt, watch=args.watch, instructions=args.instructions, dispatch=args.dispatch,
            checkpoints=checkpoints, scene_names=scene_names, load_state=args.load_state))]
        stream = events(hosts[0])
        if args.compare:
            hosts.append(stack.enter_context(engine(
                root, True, True, args.media_check, epoch=epoch,
                prompt=prompt, watch=args.watch, instructions=args.instructions, dispatch=args.dispatch)))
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
            outcome = media_result(stream, args.trace)
            outcome["compared"] = args.compare
        else:
            outcome = drive(stream, send, plays, args, witnessed=witnessed)
    if args.instructions:
        outcome.update(instructionSource=source_name, instructionCount=fetch_count,
                       instructionSha256=fetch_digest.hexdigest())
    if args.record_reference:
        write_reference(args.record_reference, epoch, prompt, digests, args.dispatch)
        outcome["recorded"] = str(args.record_reference)
    if args.check_reference:
        outcome.update(compared=True, comparison="recorded-x86")
    emit("session", **outcome)


def main():
    global OUTPUT_JSON, SUMMARY
    parser = PlayerArguments(description=__doc__, fromfile_prefix_chars="@",
                             epilog="Read a sequence of runs with @tools/siglus/school.args")
    parser.add_argument("game", type=Path, help="Path to the local CLANNAD installation")
    parser.add_argument("choices", nargs="*", type=int, help="Numbered inputs, stopping at the next menu")
    parser.add_argument("--title", type=int, action="append", help="One-based button number per run (default 1)")
    parser.add_argument("--guide", action="append", help="Walkthrough target ID, repeat for consecutive runs")
    parser.add_argument("--expect", action="append", help="Require a request or a change to BANK:INDEX=VALUE by title. Join multiple requirements with +")
    parser.add_argument("--interactive", action="store_true", help="Read numbers, exact option text, or save/restore/drop/save-file commands from stdin")
    parser.add_argument("--prompt", action="store_true", help="Include the last live message line before each menu")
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
    if (args.save_state or args.load_state) and (args.reference or args.compare or args.record_reference or args.check_reference or args.media_check):
        parser.error("--save-state and --load-state are supported only in standalone native script runs")
    SUMMARY = args.summary
    OUTPUT_JSON = args.json
    for channel in (sys.stdout, sys.stderr):
        channel.reconfigure(encoding="utf-8")
    if args.interactive and not sys.stdin.isatty():
        sys.stdin.reconfigure(encoding="utf-8")
    if args.media_check and (args.dispatch or args.guide or args.choices or args.expect or args.title or args.interactive):
        parser.error("The isolated media check has no player input or script dispatch")
    try:
        launch(args)
    except (OSError, SessionError, subprocess.SubprocessError, ValueError) as error:
        if args.json:
            emit("error", message=str(error), **(error.details if isinstance(error, SessionError) else {}))
        else:
            print(f"Session failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
