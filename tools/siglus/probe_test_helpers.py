"""Shared fixtures and stubs for Siglus probe protocol tests."""

from io import StringIO
from types import SimpleNamespace

from probe import Play

START = [
    "frame=0 scene=15 line=1 pc=0 calls=1 state=1 ctrl=1 wipe=-1",
    "title step=1 state=1 pc=0 active=-1 count=1 0(896,410,1120,456)",
    "title-ready",
]
MENU = [
    "menu scene=23 line=54 pc=7 count=2",
    "option 1 enabled=1 First",
    "option 2 enabled=1 Second",
]
DIALOG = [
    "menu scene=8 line=139 pc=1846 count=2 dialog=6 control0=7(0,0,0,0) "
    "control1=14(484,490,624,530) control2=9(652,490,792,530) control3=8(0,0,0,0)",
    "option 1 enabled=1 dialog-left",
    "option 2 enabled=1 dialog-right",
]
END = ["achievement-request scene=16 line=5 pc=9 key=ach_example", *START]
ACTION = {"labels": ["First"], "choice": "example"}
FULL = Play("example", [ACTION], expect="ach_example")


class FakeProc:
    def __init__(self, lines):
        self.stdout = iter(lines)
        self.stdin = StringIO()

    def wait(self, timeout=None):
        return 0


def make_args(**overrides):
    defaults = dict(guide=False, compare=False, dispatch=False, trace=False, interactive=False)
    defaults.update(overrides)
    return SimpleNamespace(**defaults)


def make_launch_args(game, **overrides):
    defaults = dict(
        game=game, choices=[], title=None, guide=None, expect=None,
        interactive=False, prompt=False, flow=True, checkpoints=False,
        save_state=None, load_state=None, summary=False, json=False,
        instructions=None, watch=[], dispatch=False, trace=False, epoch=1,
        media_check=False, reference=False, compare=False,
        record_reference=None, check_reference=None,
    )
    defaults.update(overrides)
    return SimpleNamespace(**defaults)
