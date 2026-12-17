"""Compile local, generated C into native executable code."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import tarfile
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import monotonic
from urllib.request import urlopen

SOURCE = Path(__file__).resolve().parent
OUT = SOURCE.parents[2] / "out/native-probe"
GENERATED = OUT / "generated"

FT = OUT / "freetype-2.13.3"

def freetype(fetch):
    if not (FT/"include/ft2build.h").is_file():
        archive = OUT / "freetype-2.13.3.tar.xz"
        sha = "0550350666d427c74daeb85d5ac7bb353acba5f76956395995311a9c6f063289"
        if not archive.is_file() and fetch:
            url = "https://distfiles.macports.org/freetype/" + archive.name
            with urlopen(url, timeout=90) as response:
                data = response.read()
            if hashlib.sha256(data).hexdigest() != sha:
                raise SystemExit("FreeType archive checksum mismatch")
            archive.write_bytes(data)
        if not archive.is_file() or hashlib.sha256(archive.read_bytes()).hexdigest()!=sha:
            raise SystemExit(f"Use --fetch-freetype or place the official FreeType 2.13.3 tar.xz at {archive}")
        with tarfile.open(archive) as f:
            f.extractall(OUT,filter="data")
    modules = """base/ftbase base/ftsystem base/ftinit base/ftdebug base/ftglyph base/ftbitmap
                base/ftbbox base/ftmm base/ftcid base/fttype1 base/ftbdf base/ftfstype base/ftstroke
                autofit/autofit truetype/truetype type1/type1 cff/cff cid/type1cid pfr/pfr
                type42/type42 winfonts/winfnt pcf/pcf bdf/bdf psaux/psaux psnames/psnames
                pshinter/pshinter sfnt/sfnt smooth/smooth raster/raster sdf/sdf svg/svg
                gzip/ftgzip lzw/ftlzw bzip2/ftbzip2""".split()
    return [FT/"src"/(m+".c") for m in modules]

def toolchain():
    binary = "zig.exe" if os.name=="nt" else "zig"
    zig = shutil.which("zig") or OUT / "cross/ziglang" / binary
    if not Path(zig).is_file():
        from importlib.util import find_spec
        spec = find_spec("ziglang")
        if spec is not None:
            zig = Path(spec.origin).parent / binary
    if not Path(zig).is_file():
        raise SystemExit("Zig 0.14.1 is required for cross-compilation")
    return Path(zig).resolve()

def build(args):
    folder = OUT / args.target
    folder.mkdir(parents=True, exist_ok=True)
    zig = toolchain()
    os.environ["ZIG_GLOBAL_CACHE_DIR"] = str(OUT / "zig-cache")
    os.environ["ZIG_LOCAL_CACHE_DIR"] = str(folder / "cache")
    common = [zig,"cc","-target",args.target,"-std=c11","-ffp-contract=off","-fno-strict-aliasing",
              "-fwrapv","-fno-sanitize=all","-fno-stack-protector","-g0","-Werror=implicit-function-declaration",
              "-Wno-constant-conversion","-Wno-tautological-constant-out-of-range-compare",
              "-Wno-tautological-compare","-I",SOURCE,"-I",GENERATED,"-I",FT/"include"]
    units = [GENERATED / name for name in (GENERATED / "units.txt").read_text().splitlines()]
    if not args.units_only:
        units.extend(freetype(args.fetch_freetype))
        units.extend(sorted(SOURCE.glob("*.c")))
    start = monotonic()
    def compile_one(path):
        obj = folder / (path.stem + ".o")
        headers = [SOURCE/"abi.h"]
        options = ["-DFT2_BUILD_LIBRARY"] if FT in path.parents else []
        if path.parent==SOURCE:
            headers.extend(SOURCE.glob("*.h"))
            headers.extend([GENERATED/"imports.h", SOURCE.parent/"checkpoint.h"])
            if path.name=="engine.c":
                headers.extend(SOURCE.parent/name for name in
                               ("session.h", "census.h", "bank_trace.h", "checkpoint_impl.h"))
            if path.name=="runtime.c":
                headers.extend([SOURCE.parent/"dispatch_test.h", SOURCE.parent/"job.h"])
        if obj.exists() and obj.stat().st_mtime > max(p.stat().st_mtime for p in [path,*headers]):
            return obj
        p = subprocess.run([*common,*options,"-O1","-c",path,"-o",obj],capture_output=True)
        if p.returncode:
            sys.stderr.buffer.write(p.stderr[:3000])
            raise RuntimeError(f"Compilation failed: {path}")
        return obj
    with ThreadPoolExecutor(args.jobs) as executor:
        futures = [executor.submit(compile_one,path) for path in units]
        try:
            objects = []
            for i,future in enumerate(futures):
                objects.append(future.result())
                if i%40==0:
                    print(f"{i+1}/{len(units)} objects in {monotonic()-start:.1f}s",flush=True)
        except BaseException:
            for f in futures:
                f.cancel()
            raise
    if not args.units_only:
        target_dir = args.bin_dir / args.target
        target_dir.mkdir(parents=True, exist_ok=True)
        exe = target_dir / ("siglus.exe" if "windows" in args.target else "siglus")
        # Hundreds of absolute paths exceed CreateProcess's 32K command line.
        # All object files already share the same target directory.
        libraries = ["-lbcrypt"] if "windows" in args.target else []
        subprocess.run([Path(zig).resolve(),"cc","-target",args.target,*(p.name for p in objects),*libraries,
                        "-o",exe.resolve()],cwd=folder,check=True)
        print(exe)
    print(f"Build took {monotonic()-start:.1f}s")

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target")
    parser.add_argument("--bin-dir", type=Path, default=OUT)
    parser.add_argument("--fetch-freetype", action="store_true")
    parser.add_argument("--units-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=min(10,os.cpu_count() or 2))
    build(parser.parse_args())
