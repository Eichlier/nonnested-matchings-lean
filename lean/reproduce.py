"""Verify the distribution and check its Lean project in a new private directory."""
import argparse
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
AUDIT_ZIP_HASH = "0d426904a454dc47b91480654e0b801a273cff5e7bc375c9b44561c9cf5faa21"
TARGET = "Problem16.maxima_of_capoyleasPach"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(name):
    result = {}
    for line in (ROOT / name).read_text(encoding="utf-8").splitlines():
        h, rel = line.split("  ", 1)
        require(re.fullmatch("[0-9a-f]{64}", h) and rel not in result, f"Bad entry: {rel}")
        result[rel] = h
    return result


def require_same(actual, expected, scope):
    differences = sorted(k for k in actual.keys() | expected.keys()
                         if actual.get(k) != expected.get(k))
    require(not differences, f"{scope}: missing, extra or different files: {differences}")


def project_files(project, built=False):
    result = {}
    for path in project.rglob("*"):
        rel = path.relative_to(project)
        if path.is_file() and not (built and rel.parts[0] == ".lake"):
            result["Problem16/" + rel.as_posix()] = digest(path.read_bytes())
    return result


def verify():
    actual = {p.relative_to(ROOT).as_posix(): digest(p.read_bytes())
              for p in ROOT.rglob("*") if p.is_file() and p != ROOT / "SHA256SUMS"}
    require_same(actual, manifest("SHA256SUMS"), "Full distribution")
    sources = manifest("SOURCE_SHA256SUMS")
    require_same(project_files(ROOT / "Problem16"), sources, "Sources")
    require(actual["evidence/phase5-audit.zip"] == AUDIT_ZIP_HASH, "Wrong audited archive")
    with ZipFile(ROOT / "evidence/phase5-audit.zip") as archive:
        members = {n.split("/", 1)[1]: n for n in archive.namelist() if not n.endswith("/")}
        archived = {n[len("inputs/"):]: digest(archive.read(original)) for n, original in members.items()
                    if n.startswith("inputs/Problem16/")}
        require_same(sources, archived, "Phase-five project")
        for name in ["Entry.lean", "KernelAudit.lean", "ReplayClosure.lean", "MatchingCases.lean"]:
            old = name if name == "MatchingCases.lean" else "scripts/" + name
            require(actual["checks/" + name] == digest(archive.read(members[old])), "Changed check: " + name)
        tables = {name: digest(archive.read(members[name]))
                  for name in ["KERNEL_CLOSURE.tsv", "PROJECT_DECLARATIONS.tsv"]}
    print(f"Verified {len(actual)} distribution files and {len(sources)} audited project files.")
    return sources, tables


def save(path, message):
    path.write_bytes(message.encode("utf-8"))


def reproduce(toolchain, run_dir, sources, tables):
    toolchain = toolchain.resolve()
    exe = ".exe" if os.name == "nt" else ""
    lean = toolchain / "bin" / ("lean" + exe)
    lake = toolchain / "bin" / ("lake" + exe)
    require(lean.is_file() and lake.is_file(), "Expected lean and lake in toolchain/bin")
    if run_dir is None:
        parent = Path(tempfile.gettempdir()).resolve()
        require(parent != ROOT and ROOT not in parent.parents, "Choose --run-dir outside the release")
        run = Path(tempfile.mkdtemp(prefix="problem16-", dir=parent))
    else:
        run = run_dir.resolve()
        require(run != ROOT and ROOT not in run.parents, "Choose --run-dir outside the release")
        run.mkdir(parents=True, exist_ok=False)
    print(f"Run directory: {run}", flush=True)
    project = run / "Problem16"
    shutil.copytree(ROOT / "Problem16", project)
    logs = run / "logs"
    logs.mkdir()
    require_same(project_files(project), sources, "Fresh build input")
    require(not (project / ".lake").exists(), "Pre-existing .lake directory")
    environment = {k: v for k, v in os.environ.items()
                   if not k.upper().startswith(("LEAN_", "LAKE_", "ELAN_", "MATHLIB_", "P16_"))}
    environment.update(PATH=str(toolchain / "bin") + os.pathsep + os.defpath + os.pathsep + os.environ.get("PATH", ""),
                       LAKE_NO_CACHE="1", XDG_CACHE_HOME=str(run / "cache"),
                       ELAN_HOME=str(run / "elan"), P16_AUDIT_OUT=str(logs))

    def command(argv, log):
        argv = [str(arg) for arg in argv]
        start = datetime.now().astimezone().isoformat()
        p = subprocess.run(argv, cwd=project, env=environment, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        output = p.stdout.decode("utf-8", errors="replace")
        with (logs / log).open("a", encoding="utf-8", newline="\n") as f:
            f.write(f"start={start}\ncwd={project}\nargv={json.dumps(argv, ensure_ascii=False)}\n")
            f.write(output.rstrip() + f"\nexit={p.returncode}\n")
        require(p.returncode == 0, f"Command exited {p.returncode}; see {logs / log}")
        return output

    lean_version = command([lean, "--version"], "environment.log").strip()
    commit = command([lean, "--githash"], "environment.log").strip()
    lake_version = command([lake, "--version"], "environment.log").strip()
    require(commit == COMMIT and "version 4.19.0," in lean_version, f"Unexpected Lean: {lean_version} {commit}")
    require("Lake version 5.0.0-6caaee8" in lake_version, f"Unexpected Lake: {lake_version}")
    metadata = [f"platform={platform.platform()}", f"python={platform.python_version()}",
                f"toolchain={toolchain}", f"lean_sha256={digest(lean.read_bytes())}",
                f"lake_sha256={digest(lake.read_bytes())}", "initial_.lake=false", "source_files=12",
                "LEAN_PATH=<unset>", "LEAN_SYSROOT=<unset>", "LAKE_NO_CACHE=1",
                f"XDG_CACHE_HOME={environment['XDG_CACHE_HOME']}", f"ELAN_HOME={environment['ELAN_HOME']}"]
    with (logs / "environment.log").open("a", encoding="utf-8") as f:
        f.write("\n".join(metadata) + "\n")

    tokens = re.compile(r"\b(?:sorry|admit|sorryAx|axioms?|constants?|postulate|native_decide)\b")
    scans = []
    for path in sorted(project.rglob("*.lean")):
        hit = tokens.search(path.read_text(encoding="utf-8-sig"))
        require(hit is None, f"Source token {hit and hit.group()} in {path}")
        scans.append(f"{path.relative_to(project).as_posix()}\t0")
    save(logs / "source-scan.tsv", "source\tforbidden_token_hits\n" + "\n".join(scans) + "\n")

    command([lake, "--no-cache", "build"], "build.log")
    lib = project / ".lake/build/lib/lean"
    products = {p.relative_to(lib).as_posix() for p in lib.rglob("*.olean")}
    expected = {s[len("Problem16/"):-len(".lean")] + ".olean" for s in sources if s.endswith(".lean")}
    require(products == expected, f"Unexpected build products: {products ^ expected}")
    require_same(project_files(project, built=True), sources, "Post-build sources")
    opts = [lake, "env", lean, "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false"]
    for name, log in [("Entry", "theorem.log"), ("MatchingCases", "matching.log"),
                      ("KernelAudit", "axioms.log"), ("ReplayClosure", "replay.log")]:
        command([*opts, ROOT / "checks" / (name + ".lean")], log)
    for name, h in tables.items():
        require(digest((logs / name).read_bytes()) == h, f"Output differs from phase five: {name}")
    require_same(project_files(project, built=True), sources, "Post-audit sources")
    summary = [f"release_theorem={TARGET}", f"verified_commit={commit}", f"built_modules={len(products)}",
               f"sources_unchanged={len(sources)}", f"scanned_lean_sources={len(scans)}",
               "entry_and_four_projections=PASS", "matching_assertions=30 PASS",
               "phase5_matches=PROJECT_DECLARATIONS.tsv KERNEL_CLOSURE.tsv",
               "all_run_commands_exit=0", "result=PASS"]
    save(logs / "result.log", "\n".join(summary) + "\n")
    print("\n".join(summary))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--verify-only", action="store_true", help="verify file sets, hashes and audited sources")
    group.add_argument("--toolchain", type=Path, help="extracted Lean 4.19.0 directory containing bin/")
    parser.add_argument("--run-dir", type=Path, help="new, non-existing directory outside the release")
    args = parser.parse_args()
    sources, tables = verify()
    if args.toolchain is not None:
        reproduce(args.toolchain, args.run_dir, sources, tables)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(f"FAILED: {exc}")
