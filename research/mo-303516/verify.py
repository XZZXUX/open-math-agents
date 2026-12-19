"""Rebuild the proof of MO 303516 with a clean search path.

    lake env python -I -B verify.py --fresh
    python -I -B verify.py --portable PATH_TO_TOOLS --fresh

The Python code orchestrates the official Lean binaries. Neither the
certificate generators nor their intermediate files are needed.
"""
from __future__ import annotations
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from shutil import which
from tempfile import TemporaryDirectory
from time import monotonic
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TARGET = "∀ m : ℕ, 6 < m → ∃ n : ℕ, 0 < n ∧ (m + n) ∣ Nat.totient m * Nat.totient n"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = """AbcResearch.linear_padic_n_log_baker
Sun303516.Height.certified
Sun303516.Analytic.CyclicSet.product_le
Sun303516.Mask.finite_product
Sun303516.Checker.enforce
Sun303516.Middle.separation
Sun303516.Wide.separation
Sun303516.no_obstruction
Sun303516.strong
Sun303516.main
Sun303516.classification
OMA.solution""".split()
CODE_FLAGS = re.compile(
    r'\b(?:sorry|admit|axiom|sorryAx|unsafe|partial|extern|implemented_by|run_cmd|'
    r'native_decide|macro|syntax|elab|simproc|initialize|attribute|opaque|IO|'
    r'reduceBool|reduceNat)\b|"')
IMPORT = re.compile(r"^import +([a-zA-Z0-9_.]+) *$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")


def say(*xs):
    print(*xs, flush=True)


def check(ok, why):
    if not ok:
        raise RuntimeError(why)


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def date():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def plan():
    files = [ROOT / "SunAudit.lean"]
    for folder in ("AbcResearch", "SunProof"):
        files.extend(sorted((ROOT / folder).rglob("*.lean")))
    names = {".".join(f.relative_to(ROOT).with_suffix("").parts): f for f in files}
    check(len(names) == len(files) == 101, "unexpected module count")
    hashes = {name: digest(f) for name, f in names.items()}
    ordered = []
    visiting = set()

    def visit(name):
        if name in ordered:
            return
        check(name not in visiting, "import cycle at " + name)
        visiting.add(name)
        s = names[name].read_text(encoding="utf8")
        # Extra hygiene screen for these sources. The kernel and axiom
        # reports are authoritative. Five upstream comments discuss holes.
        code = re.sub(r"(?s)/-.*?-/|--[^\n]*", "", s)
        flag = CODE_FLAGS.search(code)
        if flag:
            raise RuntimeError("inspect token " + flag.group() + " in " + name)
        if name == "SunAudit":
            check("theorem OMA.solution : " + TARGET + " :=" in code,
                  "audit declaration changed")
            check(re.findall(r"^#print axioms (\S+)", code, re.M) == EXPECTED,
                  "audit list changed")
        if name == "SunProof.Result":
            check("theorem main : " + TARGET + " := by" in code,
                  "target declaration changed")
        for dep in IMPORT.findall(code):
            if dep in names:
                visit(dep)
            else:
                check(dep == "Mathlib" or dep.startswith("Mathlib."),
                      "unexpected import " + dep)
        visiting.remove(name)
        ordered.append(name)

    visit("SunAudit")
    check(set(ordered) == set(names), "unreachable source files")
    return ordered, names, hashes


def environment(portable, build):
    env = os.environ.copy()
    if portable:
        root = portable.resolve()
        bindir = root / "lean-4.33.1-windows/bin"
        check((bindir / "lean.exe").is_file(), "missing portable toolchain")
        env["PATH"] = str(bindir) + os.pathsep + env["PATH"]
        math = root / "mathlib"
        paths = [math / ".lake/build/lib/lean"]
        paths.extend(sorted((math / ".lake/packages").glob("*/.lake/build/lib/lean")))
    else:
        paths = []
        for item in env.get("LEAN_PATH", "").split(os.pathsep):
            if item:
                d = Path(item).resolve()
                if d.is_dir() and d != (ROOT / ".lake/build/lib/lean").resolve():
                    paths.append(d)
    check(any((p / "Mathlib.olean").is_file() for p in paths),
          "compiled Mathlib not found. See README.md for setup.")
    for path in paths:
        for n in ["SunProof", "SunAudit.olean", "AbcResearch"]:
            check(not (path / n).exists(), "stale project artifacts in search path")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *paths]))
    env["LEAN_NUM_THREADS"] = "1"
    return env


def audit(text):
    rows = AXIOMS.findall(text)
    check([name for name, _ in rows] == EXPECTED, "missing or reordered axiom tests")
    for name, deps in rows:
        unexpected = set(re.split(r",\s*", deps)) - TRUSTED
        check(not unexpected, "unexpected axioms for " + name + " " + str(unexpected))
    say("PASS axiom audit", len(rows), "declarations")


def build_all(opts, temp):
    start = monotonic()
    tmp = Path(temp).resolve()
    check(not list(tmp.iterdir()), "build directory must start empty")
    say("Started", date())
    say("MO 303516 target", TARGET)
    say("Mathlib revision pinned in lakefile.toml", MATHLIB_REV)
    check(MATHLIB_REV in (ROOT / "lakefile.toml").read_text("utf8"), "pin mismatch")
    names, files, hashes = plan()
    say("Root SunAudit,", len(names), "local modules, Mathlib imports only")
    env = environment(opts.portable, tmp)

    def run(*cmd):
        exe = which(cmd[0], path=env["PATH"])
        check(exe is not None, "missing executable " + cmd[0])
        say("$", " ".join(map(str, cmd)).replace(str(tmp), "BUILD").replace("\\", "/"))
        clock = monotonic()
        proc = subprocess.run([exe, *cmd[1:]], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
        if proc.stdout.strip():
            say(proc.stdout.rstrip().replace(str(tmp), "BUILD").replace(str(ROOT), "ROOT"))
        say("exit", proc.returncode, "in", round(monotonic() - clock, 2), "s", date())
        check(proc.returncode == 0, "command failed " + cmd[0])
        check("sorryAx" not in proc.stdout and "uses " + chr(96) + "sorry" not in proc.stdout,
              "admission detected")
        return proc.stdout

    version = run("lean", "--version")
    check("version 4.33.1," in version and LEAN_COMMIT in version,
          "unexpected Lean version or revision")
    for i, name in enumerate(names, 1):
        rel = files[name].relative_to(ROOT)
        out = tmp / rel.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        check(not out.exists() and digest(files[name]) == hashes[name], "source or build changed")
        say(f"[{i}/{len(names)}]", hashes[name], rel.as_posix())
        result = run("lean", "-j", str(opts.jobs), "-s", "65536", "-T", "3000000",
                     "-o", str(out), rel.as_posix())
        check(out.is_file(), "missing output for " + name)
        if name == "SunAudit":
            audit(result)
    say("PASS clean build of all", len(names), "modules")
    if opts.fresh:
        result = run("leanchecker", "-v", "--fresh", "SunAudit")
        check("replaying SunAudit with --fresh" in result, "replay not confirmed")
        say("PASS fresh kernel replay of SunAudit with imports")
    check(all(digest(files[n]) == hashes[n] for n in names), "source changed during audit")
    say("PASS source hashes unchanged")
    say("PASS OMA.solution and Sun303516.strong", date(), round(monotonic() - start, 2), "s")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--portable", type=Path, help="portable tool and mathlib directory")
    parser.add_argument("--build-dir", type=Path, help="keep results in a new directory")
    parser.add_argument("--fresh", action="store_true", help="also run leanchecker --fresh")
    parser.add_argument("--jobs", type=int, default=2, help="threads per Lean process")
    opts = parser.parse_args()
    check(1 <= opts.jobs <= 64, "invalid --jobs")
    if opts.build_dir:
        opts.build_dir.mkdir(parents=True, exist_ok=False)
        build_all(opts, opts.build_dir)
    else:
        with TemporaryDirectory(prefix="sun-lean-") as folder:
            build_all(opts, folder)
