"""Build the local text runner and, on Windows, its optional x86 reference."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

from probe import check_assets, EXE, HERE, host_dir, host_target, OUT, SessionError


TARGETS = tuple(f"{cpu}-{os_name}" for cpu in ("x86_64", "aarch64")
                for os_name in ("macos", "linux-musl", "windows-gnu"))


def msvc_env():
    if os.environ.get("VSCMD_ARG_TGT_ARCH") == "x86" and shutil.which("cl"):
        return os.environ
    installer = Path(os.environ["ProgramFiles(x86)"]) / "Microsoft Visual Studio/Installer/vswhere.exe"
    base = subprocess.check_output([
        installer, "-latest", "-products", "*", "-requires", "Microsoft.VisualStudio.Component.VC.Tools.x86.x64",
        "-property", "installationPath", "-utf8"], encoding="utf-8").strip()
    script = Path(base) / "VC/Auxiliary/Build/vcvars32.bat"
    if not base or not script.is_file():
        raise SessionError("Install the MSVC x86 C++ build tools or use an x86 developer prompt")
    output = subprocess.check_output(["cmd.exe", "/d", "/u", "/c", "call", script, ">nul", "&&", "set"],
                                     encoding="utf-16le")
    return dict(line.split("=", 1) for line in output.splitlines() if "=" in line and not line.startswith("="))


def reference(root, target):
    if os.name != "nt":
        raise SessionError("The loaded x86 reference needs Windows with MSVC")
    target.mkdir(parents=True, exist_ok=True)
    exe = target / "dispatch_probe.exe"
    env = msvc_env()
    compiler = shutil.which("cl.exe", path=env.get("Path", env.get("PATH")))
    if not compiler:
        raise SessionError("Could not locate the x86 C++ compiler")
    subprocess.run([
        compiler, "/nologo", "/std:c11", "/W4", "/O2", "/utf-8", "/c", "/DSIGLUS_X86_DEVICE",
        HERE / "native/storage.c", HERE / "native/video.c",
    ], cwd=target, env=env, check=True)
    subprocess.run([
        compiler, "/nologo", "/std:c++17", "/EHsc", "/W4", "/O2", "/utf-8",
        "/Fe:dispatch_probe.exe", HERE / "dispatch_probe.cpp", HERE / "x86_video.cpp",
        "storage.obj", "video.obj", "/link", "/BASE:0x10000000", "/MANIFEST:EMBED", "/LARGEADDRESSAWARE",
    ], cwd=target, env=env, check=True)
    subprocess.run([exe, root / EXE], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", type=Path)
    parser.add_argument("--target", choices=TARGETS, action="append", help="Repeat to cross-compile several targets")
    parser.add_argument("--reference", action="store_true", help="Also build and test the Windows x86 reference")
    parser.add_argument("--fetch-freetype", action="store_true", help="Fetch the pinned FreeType source archive")
    parser.add_argument("--jobs", type=int, default=min(10, os.cpu_count() or 2))
    args = parser.parse_args()
    root = args.game.resolve()
    check_assets(root)
    OUT.mkdir(parents=True, exist_ok=True)
    destination = host_dir()
    if args.reference:
        reference(root, destination)
    subprocess.run([sys.executable, "-B", HERE / "native/generate.py", root / EXE,
                    OUT / "generated"], check=True)
    for target in args.target or [host_target()]:
        subprocess.run([sys.executable, "-B", HERE / "native/build.py", target,
                        "--bin-dir", destination, "--jobs", str(args.jobs), *(["--fetch-freetype"] if args.fetch_freetype else [])], check=True)
        if target == host_target():
            binary = destination / target / ("siglus.exe" if os.name == "nt" else "siglus")
            subprocess.run([binary, EXE], cwd=root, check=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, SessionError, subprocess.SubprocessError) as error:
        sys.exit(f"Build failed: {error}")
