# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""The steps of the GitHub Action in action.yml. See docs/github-action.md.

  python3 -I diesis_action.py prepare | install | export | check

Every input comes through the environment and none is ever part of a shell line. Every way out
other than an accepted check ends with a status that is not 0 and with a sentence that says why.
Only the standard library is used. `python3 -I` keeps files of the checked project from being
imported in place of it.
"""
import hashlib
import html
import io
import json
import mmap
import os
import re
import secrets
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent

# Lean version: the NuGet package with its rules, and the command in it. docs/lean-versions.md says
# why 4.35.0 shares a build with 4.36.0. That build checks 4.33.1 to 4.34.1 too, but these have no
# LeanExport library, from which the exporter of this action is made.
CHECKERS = {
    "4.35.0": ("Diesis", "diesis"),
    "4.36.0": ("Diesis", "diesis"),
    "4.37.0": ("Diesis.Lean.4.37.0", "diesis-4.37.0"),
    "4.37.1": ("Diesis.Lean.4.37.1", "diesis-4.37.1"),
    "4.38.0-rc1": ("Diesis.Lean.4.38.0-rc1", "diesis-4.38.0-rc1"),
}
NUGET = "https://api.nuget.org/v3/index.json"

# Installed only if the runner has no elan. The digests are those of the release on GitHub.
ELAN = "4.5.0"
ELAN_SHA256 = {
    "x86_64": "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4",
    "aarch64": "bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695",
}

STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
SHOWN = 10  # Entries of a list in the summary, and annotations. The counts are always complete.


class NoVerdict(Exception):
    """The run ends without an answer. The text says why, for the person who reads the summary."""


# ---- what the runner reads -----------------------------------------------------------------------

def output(name, value):
    """Sets an output of the step. A random delimiter keeps a value from setting another one."""
    path = os.environ.get("GITHUB_OUTPUT")
    if path:
        end = f"end-{secrets.token_hex(16)}"
        with open(path, "a", encoding="utf-8") as out:
            out.write(f"{name}<<{end}\n{value}\n{end}\n")


def summary(text):
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        with open(path, "a", encoding="utf-8") as out:
            out.write(text.rstrip("\n") + "\n\n")


def escape(text, in_property=False):
    text = str(text).replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    return text.replace(":", "%3A").replace(",", "%2C") if in_property else text


def annotate(message, title, file=None, line=None):
    where = f"file={escape(file, True)}," if file else ""
    where += f"line={int(line)}," if file and line else ""
    print(f"::error {where}title={escape(title, True)}::{escape(message)}", flush=True)


def code(text):
    """A name or message from the project, as text that cannot become markup in the summary."""
    text = re.sub(r"\s+", " ", str(text))
    return "<code>" + html.escape(text).replace("|", "&#124;").replace("`", "&#96;") + "</code>"


def say(text):
    print(text, flush=True)


class group:
    def __init__(self, title):
        self.title = title

    def __enter__(self):
        say(f"::group::{escape(self.title)}")

    def __exit__(self, *_):
        say("::endgroup::")


def run_visible(command, **options):
    """Runs a command of the project with its output in the log, where it can set nothing."""
    token = secrets.token_hex(16)
    say(f"::stop-commands::{token}")
    try:
        return subprocess.run(command, stdin=subprocess.DEVNULL, **options).returncode
    finally:
        say(f"\n::{token}::")


# ---- the inputs ----------------------------------------------------------------------------------

def given(name, default=""):
    return os.environ.get(f"DIESIS_INPUT_{name}", default).strip()


def lines_of(text):
    return [line.strip() for line in text.splitlines() if line.strip()]


def with_pin(text, what):
    """NAME or NAME=SHA256, the way the checker reads them."""
    name, equals, pin = text.rpartition("=")
    if not equals:
        name, pin = text, None
    else:
        name, pin = name.strip(), pin.strip().lower()
        if not re.fullmatch(r"[0-9a-f]{64}", pin):
            raise NoVerdict(f"The {what} '{text}' must be NAME or NAME=SHA256, with 64 hexadecimal digits.")
    if not name or any(ord(c) < 32 for c in name):
        raise NoVerdict(f"The {what} '{text}' has no name.")
    return name, pin


def wanted_theorems():
    return [with_pin(line, "theorem") for line in lines_of(given("THEOREMS"))]


def allowed_axioms():
    entries = [with_pin(e.strip(), "axiom") for e in re.split(r"[,\n]", given("ALLOW_AXIOMS")) if e.strip()]
    for name, pin in entries:
        if pin is None and name not in STANDARD_AXIOMS:
            raise NoVerdict(
                f"The axiom '{name}' must be allowed as {name}=SHA256. An axiom allowed by its name alone "
                "could state anything. A run that refuses the axiom shows the line to copy.")
    return entries


def wanted_modules():
    modules = given("MODULES").split()
    for m in modules:
        if m.startswith("-") or not re.fullmatch(r"[^\x00-\x20/+:@]+", m):
            raise NoVerdict(f"'{m}' in `modules` is not the name of a Lean module.")
    return modules


def project_dir():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    project = (root / (given("PATH") or ".")).resolve()
    if project != root and root not in project.parents:
        raise NoVerdict("`path` must be inside the workspace.")
    if not project.is_dir():
        raise NoVerdict(f"There is no directory '{given('PATH')}'. Is the repository checked out?")
    return project


def export_input():
    text = given("EXPORT")
    if not text:
        return None
    path = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve() / text
    if not path.is_file():
        raise NoVerdict(f"There is no export '{text}'.")
    return path


def work_dir():
    return Path(os.environ["DIESIS_WORK"])


def supported(version, where):
    if version not in CHECKERS:
        names = list(CHECKERS)
        raise NoVerdict(
            f"{where} Lean {version}, and Diesis has no checker with the rules of that version. "
            f"It has one for Lean {', '.join(names[:-1])} and {names[-1]}. "
            "Nothing was checked: the rules of another version could give another answer.")
    return version


def version_of_toolchain(project):
    """The project's Lean version, from the lean-toolchain that elan would use."""
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    folder = project
    while not (folder / "lean-toolchain").is_file():
        if folder in (root, folder.parent):
            raise NoVerdict("The project has no lean-toolchain file, so its Lean version is not known.")
        folder = folder.parent
    text = (folder / "lean-toolchain").read_text(encoding="utf-8", errors="replace").strip()
    match = re.fullmatch(r"(?:leanprover/lean4:)?v?(\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?)", text)
    if not match:
        return supported(text[:80] or "(empty)", "The project's lean-toolchain asks for")
    return supported(match[1], "The project uses")


def version_of_export(path):
    """The version in the export's first line. The checker itself reads and enforces it again."""
    with open(path, "rb") as file:
        first = file.readline(65536)
    try:
        version = json.loads(first)["meta"]["lean"]["version"]
        if not isinstance(version, str):
            raise ValueError
    except (ValueError, KeyError, TypeError):
        raise NoVerdict("The export does not begin with a line that names its Lean version.") from None
    return supported(version[:80], "The export was written by")


def released_version():
    """The release this copy of the action belongs to: the version in the project file of the tool."""
    text = (HERE.parent / "src/Diesis.Cli/Diesis.Cli.csproj").read_text(encoding="utf-8-sig")
    return re.search(r"<Version>([^<]+)</Version>", text)[1]


# ---- prepare: read everything that can be wrong before anything is downloaded ----------------------

def prepare():
    if sys.platform != "linux" or os.uname().machine not in ELAN_SHA256:
        raise NoVerdict("The action runs on Linux, on x64 and arm64. Use `runs-on: ubuntu-latest`.")
    theorems = wanted_theorems()
    allowed_axioms()
    wanted_modules()
    version = given("VERSION") or released_version()
    if not re.fullmatch(r"\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?", version):
        raise NoVerdict(f"`version` must be one exact version, not '{version}'.")
    export = export_input()
    if export:
        if not theorems:
            raise NoVerdict(
                "`export` needs `theorems`. A file that was cut at the end of a line is a valid smaller export, "
                "so only the names of the theorems show that they are still there.")
        lean = version_of_export(export)
    else:
        project = project_dir()
        if not any((project / f).is_file() for f in ("lakefile.toml", "lakefile.lean")):
            raise NoVerdict("The project has no lakefile.toml and no lakefile.lean. Set `path` to the Lean project.")
        lean = version_of_toolchain(project)
        output("cache-path", dependencies_to_cache(project))
        output("cache-key", cache_key(project, lean))
    work = Path(tempfile.mkdtemp(prefix="diesis-", dir=os.environ.get("RUNNER_TEMP")))
    output("work", work)
    output("lean", lean)
    output("version", version)
    output("dotnet", json.loads((HERE.parent / "global.json").read_text(encoding="utf-8-sig"))["sdk"]["version"])
    say(f"Lean {lean}, checked by {CHECKERS[lean][0]} {version}.")


def packages_of(project):
    """The dependencies in the manifest, by name."""
    try:
        manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
        return {p["name"] for p in manifest["packages"]} | {manifest.get("name")}
    except (OSError, ValueError, KeyError, TypeError):
        return set()


def dependencies_to_cache(project):
    """The folder of built dependencies, or nothing where a cache of ours would not help."""
    packages = packages_of(project)
    folder = project / ".lake/packages"
    if len(packages) < 2 or "mathlib" in packages or folder.exists():
        return ""
    return folder


def cache_key(project, lean):
    """Exact: the Lean version, the machine and the files that fix every dependency."""
    digest = hashlib.sha256()
    for name in ("lake-manifest.json", "lakefile.toml", "lakefile.lean"):
        path = project / name
        data = path.read_bytes() if path.is_file() else b"-"
        digest.update(f"{name} {len(data)}\n".encode() + data)
    return f"diesis-lake-{os.uname().machine}-{lean}-{digest.hexdigest()}"


# ---- install: the checker, from nuget.org by its exact version -------------------------------------

def tool_environment(work):
    """What the checker may see: nothing the project's build could have left behind for it."""
    keep = ("PATH", "HOME", "LANG", "DOTNET_ROOT", "SSL_CERT_FILE", "SSL_CERT_DIR", "HTTPS_PROXY", "https_proxy")
    environment = {k: os.environ[k] for k in keep if k in os.environ}
    environment.update(
        DOTNET_CLI_HOME=str(work / "dotnet-home"), NUGET_PACKAGES=str(work / "nuget"), TMPDIR=str(work),
        DOTNET_CLI_TELEMETRY_OPTOUT="1", DOTNET_NOLOGO="1", DOTNET_GENERATE_ASPNET_CERTIFICATE="false",
        DOTNET_SKIP_WORKLOAD_INTEGRITY_CHECK="1")
    return environment


def install():
    work = work_dir()
    package, command = CHECKERS[os.environ["DIESIS_LEAN"]]
    version = os.environ["DIESIS_VERSION"]
    # A folder of packages instead of nuget.org, to test this action before a release.
    source = os.environ.get("DIESIS_ACTION_TEST_SOURCE") or NUGET
    # A configuration of our own, in a folder of our own: the project's files choose no source.
    config = work / "nuget.config"
    config.write_text(
        '<?xml version="1.0" encoding="utf-8"?>\n<configuration><packageSources><clear />'
        f'<add key="source" value="{html.escape(source)}" /></packageSources></configuration>\n', encoding="utf-8")
    result = subprocess.run(
        ["dotnet", "tool", "install", package, "--version", f"[{version}]", "--configfile", str(config),
         "--tool-path", str(work / "tool")],
        cwd=work, env=tool_environment(work), stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
    say(result.stdout.strip())
    if result.returncode != 0 or not (work / "tool" / command).is_file():
        raise NoVerdict(f"The checker {package} {version} could not be installed from {source}.")


# ---- export: build the project and write its declarations ------------------------------------------

def find_elan():
    """The folder with elan and lake, installing elan first where there is none."""
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    on_path = shutil.which("elan")
    if on_path:
        return Path(on_path).parent
    if not (home / "bin/elan").is_file():
        machine = os.uname().machine
        url = f"https://github.com/leanprover/elan/releases/download/v{ELAN}/elan-{machine}-unknown-linux-gnu.tar.gz"
        say(f"Installing elan {ELAN}")
        with urllib.request.urlopen(url, timeout=120) as reply:
            data = reply.read()
        if hashlib.sha256(data).hexdigest() != ELAN_SHA256[machine]:
            raise NoVerdict(f"The download of elan {ELAN} does not have the expected SHA-256.")
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            program = archive.extractfile("elan-init").read()
        setup = work_dir() / "elan-init"
        setup.write_bytes(program)
        setup.chmod(0o700)
        subprocess.run([str(setup), "-y", "--no-modify-path", "--default-toolchain", "none"], check=True)
    return home / "bin"


def lean_root(elan, lean):
    """Fetches the toolchain where it is missing and returns its folder."""
    toolchain = f"leanprover/lean4:v{lean}"
    command = [str(elan / "elan"), "run", "--install", toolchain, "lean"]
    for attempt in range(3):
        result = subprocess.run(command + ["--print-prefix"], capture_output=True, text=True, cwd=work_dir())
        if result.returncode == 0:
            break
        say(result.stderr.strip())
        time.sleep(5 * attempt)
    else:
        raise NoVerdict(f"Lean {lean} could not be installed.")
    root = Path(result.stdout.strip())
    said = subprocess.run([str(root / "bin/lean"), "--version"], capture_output=True, text=True).stdout
    if f"(version {lean}," not in said:
        raise NoVerdict(f"Lean {lean} was asked for, and the installed one says: {said.strip()}")
    return root


def compile_exporter(root):
    """Compiles Export.lean against the exporter library of the project's own Lean version."""
    work = work_dir()
    library = root / "lib/lean/libLeanExport.a"
    if not library.is_file():
        raise NoVerdict(f"The Lean toolchain in {root} has no export library.")
    environment = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_CC")}
    shutil.copyfile(HERE / "Export.lean", work / "Export.lean")
    for command in (
            [root / "bin/lean", "-c", work / "Export.c", work / "Export.lean"],
            [root / "bin/leanc", "-O1", "-o", work / "export", work / "Export.c", library]):
        if subprocess.run([str(c) for c in command], cwd=work, env=environment).returncode != 0:
            raise NoVerdict("The exporter could not be compiled with the project's Lean version.")


def quoted(component):
    """A part of a path as a part of a module name."""
    return component if re.fullmatch(r"[^\W\d]\w*[!?']*", component) else f"«{component}»"


def lake_paths(lake, project, name):
    result = subprocess.run([*lake, "env", "printenv", name], cwd=project, capture_output=True, text=True)
    return [Path(p) for p in result.stdout.strip().split(":") if p]


def built_modules(project, sources):
    """The project's modules that the build has made and that still have a source file."""
    library = project / ".lake/build/lib/lean"
    found, stale = {}, []
    for path in sorted(library.rglob("*.olean")):
        parts = path.relative_to(library).with_suffix("").parts
        source = next((s for s in (f.joinpath(*parts).with_suffix(".lean") for f in sources) if s.is_file()), None)
        if source:
            found[".".join(map(quoted, parts))] = source
        else:
            stale.append(".".join(parts))
    if stale:
        say(f"Left out, for want of a source file: {', '.join(stale[:SHOWN])}")
    return found


def export():
    work, project, lean = work_dir(), project_dir(), os.environ["DIESIS_LEAN"]
    theorems, modules = wanted_theorems(), wanted_modules()
    times = {}
    started = time.monotonic()
    with group(f"Lean {lean}"):
        elan = find_elan()
        root = lean_root(elan, lean)
        compile_exporter(root)
    times["Lean and exporter"] = time.monotonic() - started

    # The files through which a step speaks to the runner are not for the project's build.
    speaks = {k: os.environ.pop(k) for k in ("GITHUB_ENV", "GITHUB_PATH", "GITHUB_OUTPUT", "GITHUB_STATE",
                                             "GITHUB_STEP_SUMMARY") if k in os.environ}
    try:
        build_and_export(work, project, lean, elan, root, theorems, modules, times)
    finally:
        os.environ.update(speaks)
    output("export", work / "export.ndjson")


def build_and_export(work, project, lean, elan, root, theorems, modules, times):
    os.environ["PATH"] = f"{elan}:{os.environ['PATH']}"
    os.environ["ELAN_TOOLCHAIN"] = f"leanprover/lean4:v{lean}"
    lake = [str(elan / "lake")]
    started = time.monotonic()
    with group("Build the project"):
        if "mathlib" in packages_of(project):
            # Without the published build of Mathlib this would take hours. If it fails, so may the time limit.
            if run_visible([*lake, "exe", "cache", "get"], cwd=project) != 0:
                say("The published build of Mathlib could not be fetched. Building what is missing.")
        if run_visible([*lake, "build", *(f"+{m}" for m in modules)], cwd=project) != 0:
            raise NoVerdict("The project does not build, so there was nothing to check. The log of this step says why.")
    times["Build"] = time.monotonic() - started

    sources = [s for s in lake_paths(lake, project, "LEAN_SRC_PATH") if root not in s.parents]
    if not modules:
        modules = list(built_modules(project, sources))
        if not modules:
            raise NoVerdict(
                "`lake build` made no module of this project. Give the project a default target, or name the "
                "modules to check in `modules`.")
    say(f"Modules: {', '.join(modules[:SHOWN])}{f' and {len(modules) - SHOWN} more' if len(modules) > SHOWN else ''}")
    (work / "modules").write_text("".join(f"{m}\n" for m in modules), encoding="utf-8")
    (work / "theorems").write_text("".join(f"{name}\n" for name, _ in theorems), encoding="utf-8")

    started = time.monotonic()
    path = work / "export.ndjson"
    with open(path, "wb") as out, open(work / "export.log", "wb") as log:
        # A panic in the exporter would otherwise leave a line out and go on.
        result = subprocess.run(
            [*lake, "env", str(work / "export"), *(str(work / f) for f in ("modules", "theorems", "declarations"))],
            cwd=project, env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"}, stdin=subprocess.DEVNULL,
            stdout=out, stderr=log)
    problem = (work / "export.log").read_text(encoding="utf-8", errors="replace").strip()
    if problem:
        say(problem[-4000:])
    if result.returncode != 0:
        clash = " Two of its modules declare the same name, so they cannot be loaded together. Name one set in " \
                "`modules`, and use the action once for each." if "already contains" in problem else ""
        raise NoVerdict(f"The project's declarations could not be exported.{clash}"
                        + (f" The exporter said: {problem.splitlines()[-1][:300]}" if problem else ""))
    times["Export"] = time.monotonic() - started

    facts, _ = project_facts(work)
    if facts.get("declarations", 0) == 0:
        raise NoVerdict(f"The modules {', '.join(modules[:SHOWN])} declare nothing, so there was nothing to check.")
    (work / "facts.json").write_text(json.dumps(
        {"times": times, "modules": len(modules), "sources": [str(s) for s in sources]}), encoding="utf-8")
    say(f"Exported {path.stat().st_size / 1e6:,.0f} MB in {times['Export']:.1f} s.")


def project_facts(work):
    """What the exporter noted about the project's own declarations. For messages only."""
    try:
        with open(work / "declarations", encoding="utf-8") as file:
            facts = json.loads(file.readline())
            return facts, [json.loads(line) for line in file]
    except (OSError, ValueError):
        return {}, []


# ---- check: ask the checker, and believe only a complete answer -------------------------------------

def name_part(text):
    """One part of a name, as the checker's options read it."""
    return f"«{text}»" if not text or re.fullmatch(r"[0-9]+", text) or re.search(r"[.«»]", text) else text


def axioms_in(path):
    """The names of all axiom records in the export, in file order."""
    names = []
    if path.stat().st_size == 0:
        return names
    with open(path, "rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as data:
        def line_at(start):
            end = data.find(b"\n", start)
            return json.loads(data[start:end if end >= 0 else len(data)])

        def full_name(index, before):
            parts = []
            while index:
                start = data.rfind(b'\n{"in":%d,' % index, 0, before)
                if start < 0:
                    raise ValueError(f"no name {index}")
                record = line_at(start + 1)
                part = record.get("str") or record["num"]
                parts.append(name_part(part["str"]) if "str" in part else str(part["i"]))
                index, before = int(part["pre"]), start + 1
            return ".".join(reversed(parts))

        at = data.find(b'\n{"axiom":')
        while at >= 0:
            names.append(full_name(int(line_at(at + 1)["axiom"]["name"]), at + 1))
            at = data.find(b'\n{"axiom":', at + 1)
    return names


def workers(export_size, processors, memory):
    """How many threads check: one for each processor, at most 8, and no more than the memory allows."""
    # One thread needs about three times the size of the export, and each further one up to 0.2 GB
    # on a file of 0.4 GB and more on a larger one. An unknown amount of memory is no reason to try.
    room = (memory - 4 * export_size) // 10**9
    return max(1, min(8, processors, room))


def machine():
    """The processors this process may use and the bytes of memory, 0 when they cannot be told."""
    try:
        memory = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    except (AttributeError, OSError, ValueError):
        memory = 0
    allowed = getattr(os, "sched_getaffinity", None)
    return len(allowed(0)) if allowed else os.cpu_count() or 1, max(0, memory)


def checker_command(program, path, report, theorems, allowed, axioms, jobs):
    command = [str(program), "--check-export", str(path), "--json", str(report), "--jobs", str(jobs)]
    for name, pin in theorems:
        command += ["--target", name] if pin is None else ["--expect-statement", f"{name}={pin}"]
    if not theorems:
        command.append("--all-theorems")
    # Every axiom is a target too. So an unfinished definition is refused even if no theorem uses it.
    for name in axioms:
        command += ["--expect-kind", f"{name}=axiom"]
    return command + ["--allow-axioms", ",".join(n if p is None else f"{n}={p}" for n, p in allowed)]


def read_report(path):
    try:
        report = json.loads(path.read_text(encoding="utf-8"))
        return report if report.get("schema") == "diesis-gate-report-1" else {}
    except (OSError, ValueError, AttributeError):
        return {}


def doubts(report, lean, axiom_count, theorems, axioms, own_theorems):
    """Every reason not to believe an exit status of 0. An empty list means accepted."""
    counts = report.get("declarations") or {}
    targets = {t.get("name"): t for t in report.get("targets") or []}
    asked = [name for name, _ in theorems] + list(axioms)
    checks = {
        "the report does not say accepted": report.get("verdict") == "accepted" and report.get("exitCode") == 0,
        "the axioms and theorems were not judged": report.get("policyJudged") is True,
        "the report lists failures": report.get("failures") == [],
        "a target did not pass": bool(targets) and all(t.get("passed") is True for t in targets.values()),
        "a target is missing from the report": all(name in targets for name in asked),
        "a theorem of the project is missing from the export":
            bool(theorems) or sum(t.get("kind") == "theorem" for t in targets.values()) >= own_theorems,
        "the report is about another Lean version": (report.get("export") or {}).get("lean") == lean,
        "not every declaration was checked": counts.get("total", 0) > 0 and all(
            counts.get(k) == 0 for k in ("failed", "declined", "notReached", "admittedFromManifest")),
        "the export has axioms that were not recognized": counts.get("assumedAxiomsChecked") == axiom_count,
    }
    return [reason for reason, fine in checks.items() if not fine]


def memory_kill(status):
    return status in (75, -signal.SIGKILL, 128 + signal.SIGKILL)


def check():
    work, lean = work_dir(), os.environ["DIESIS_LEAN"]
    theorems, allowed = wanted_theorems(), allowed_axioms()
    own_export = export_input()
    path = own_export or work / "export.ndjson"
    try:
        found = axioms_in(path)
    except (ValueError, KeyError, TypeError, AttributeError):
        found = None  # Not as an exporter writes it. The checker says what is wrong with it.
    # An export from elsewhere can hold more than the theorems asked for rest on.
    axioms = [] if found is None or (own_export and theorems) else found
    axioms = [a for a in axioms if a not in {name for name, _ in theorems}]

    package, command = CHECKERS[lean]
    report_path, log_path = work / "report.json", work / "check.log"
    started = time.monotonic()
    jobs = workers(path.stat().st_size, *machine())
    while True:
        report_path.unlink(missing_ok=True)
        with open(log_path, "wb") as log:
            status = subprocess.run(
                checker_command(work / "tool" / command, path, report_path, theorems, allowed, axioms, jobs),
                cwd=work, env=tool_environment(work), stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT
            ).returncode
        if jobs == 1 or not memory_kill(status):
            break
        # Several threads hold more than one does, so running out with them says little.
        jobs = 1
    seconds = time.monotonic() - started
    log = log_path.read_text(encoding="utf-8", errors="replace")
    report = read_report(report_path)
    output("report", report_path)
    output("log", log_path)

    verdict, reason = {
        0: ("accepted", ""),
        1: ("rejected", "The checker found a declaration that is not valid."),
        2: ("undecided", "The checker could not decide this export."),
        3: ("refused", "Every declaration is valid, but a theorem asked for is missing or is not what was expected."),
    }.get(status, ("undecided", f"The checker stopped with status {status} and gave no verdict."))
    if memory_kill(status):
        reason = "The checker ran out of memory. Name fewer `modules` or `theorems`, or use a larger runner."
    if status == 3 and any(t.get("disallowedAxioms") for t in report.get("targets") or []):
        reason = "Every declaration is valid, but not everything rests only on the allowed axioms."
    if status == 0:
        own_theorems = sum(d["kind"] == "theorem" for d in project_facts(work)[1])
        wrong = doubts(report, lean, -1 if found is None else len(found), theorems, axioms, own_theorems)
        if wrong:
            verdict, reason = "undecided", f"The checker ended without a fault, but {wrong[0]}."
    elif status in (1, 2, 3) and report.get("exitCode") != status:
        verdict, reason = "undecided", "The checker's report does not match its exit status."
    if status == 1 and report.get("reason") == "malformed-export":
        reason = "The export is not well formed."

    tell(work, verdict, reason, report, log, seconds, lean, package, theorems, allowed)
    return 0 if verdict == "accepted" else 1


# ---- the result, for people -------------------------------------------------------------------------

HEADLINES = {
    "accepted": "✅ Accepted",
    "rejected": "❌ Rejected",
    "refused": "❌ Refused",
    "undecided": "⚠️ Undecided",
}


def axiom_words(name):
    return f"{code(name)} (an unfinished proof, <code>sorry</code>)" if name == "sorryAx" else code(name)


def source_of(declaration, facts):
    """The file of a declaration, relative to the workspace, or nothing."""
    workspace = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    parts = [p.strip("«»") for p in declaration["module"].split(".")]
    for folder in facts.get("sources", []):
        path = Path(folder).joinpath(*parts).with_suffix(".lean")
        if path.is_file() and workspace in path.resolve().parents:
            return str(path.resolve().relative_to(workspace))
    return None


def kernel_failures(log):
    found = re.findall(r"^  !! (?:FIRST FAILURE|FAILURE ROOT|FIRST BUDGET EXHAUSTION|BUDGET ROOT): "
                       r"(.+?) index=\d+/\d+ (?:\[[^\]]*\] )?(.*)$", log, re.M)
    if not found:
        found = [("", m) for m in re.findall(r"^(?:REJECTED|DECLINED)\s+(.*)$", log, re.M)]
    return found


def tell(work, verdict, reason, report, log, seconds, lean, package, theorems, allowed):
    try:
        facts = json.loads((work / "facts.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        facts = {}
    _, own = project_facts(work)
    by_name = {d["name"]: d for d in own}
    targets = report.get("targets") or []
    counts = report.get("declarations") or {}
    failed = [t for t in targets if not t.get("passed")]
    in_use = sorted({a for t in targets for a in t.get("axioms") or []})
    bad = sorted({a for t in failed for a in t.get("disallowedAxioms") or []})
    problems = []  # (message, declaration)

    if verdict in ("rejected", "undecided"):
        problems = [(f"{name}: {why}" if name else why, by_name.get(name)) for name, why in kernel_failures(log)]
    if verdict == "refused":
        # First where an axiom comes in, then what else is wrong. The rest only follows from it.
        for d in own:
            names = [a for a in d["axioms"] if a in bad]
            if names:
                what = "is unfinished (sorry)" if "sorryAx" in names else f"uses the axiom {', '.join(names)}"
                problems.append((f"{d['name']} {what}", d))
            elif d["kind"] == "axiom" and d["name"] in bad:
                problems.append((f"{d['name']} is an axiom that is not allowed", d))
        named = {name for name, _ in theorems}
        problems += [(f"{t['name']} {why}", by_name.get(t["name"])) for t in failed for why in t["failures"]
                     if not problems or t["name"] in named]
        problems += [(f, None) for f in report.get("failures") or []
                     if not problems and not targets or f.startswith(("--all-theorems", "the axiom "))]

    lines = [f"## {HEADLINES[verdict]} by Diesis", ""]
    if verdict == "accepted":
        subject = f"the {len(theorems)} named theorem{'s' * (len(theorems) != 1)}" if theorems else "every theorem"
        lines.append(f"Every declaration is valid, and {subject} rest{'s' * (len(theorems) < 2)} only on the allowed axioms.")
    else:
        lines.append(reason)
    lines += ["", "| | |", "|---|---|"]
    if counts:
        total = counts.get("checked", 0) + counts.get("assumedAxiomsChecked", 0)
        lines.append(f"| Declarations checked | {total:,}"
                     + (f", of them {len(own):,} from this project" if own and not theorems else "")
                     + (f"; {counts['failed']:,} are not valid" if counts.get("failed") else "") + " |")
    if report.get("policyJudged"):
        lines.append(f"| Axioms in use | {', '.join(map(axiom_words, in_use)) or 'none'} |")
    lines.append(f"| Lean | {code(lean)} |")
    lines.append(f"| Checker | {code(report.get('kernel') or package)} |")
    timed = ", ".join(f"{k.lower()} {v:.0f} s" for k, v in (facts.get("times") or {}).items())
    lines.append(f"| Time | {timed + ', ' if timed else ''}check {seconds:.1f} s |")

    if problems:
        lines += ["", "### What is wrong", ""]
        for message, d in problems[:SHOWN]:
            file = source_of(d, facts) if d else None
            place = f" in {code(file)}" + (f", line {d['line']}" if d.get("line") else "") if file else ""
            lines.append(f"- {code(message[:500])}{place}")
            annotate(message[:500], f"{verdict.capitalize()} by Diesis", file, d.get("line") if file else None)
        if len(problems) > SHOWN:
            lines.append(f"- and {len(problems) - SHOWN:,} more")
    elif verdict != "accepted":
        annotate(reason, f"{verdict.capitalize()} by Diesis")
    if verdict == "refused" and bad:
        follow = len([t for t in failed if t.get("kind") == "theorem"])
        lines += ["", f"{follow:,} theorem{'s' * (follow != 1)} rest{'s' * (follow == 1)} on what is not allowed."]
        pins = [t for t in targets if t.get("kind") == "axiom" and t["name"] in bad and t["name"] != "sorryAx"]
        if pins:
            lines += ["", "To allow an axiom after reading its statement, add its line to `allow-axioms`:", "", "<pre>"]
            lines += [html.escape(f"{t['name']}={t['statement']}") for t in pins[:SHOWN]] + ["</pre>"]
    if theorems and targets:
        lines += ["", "| Theorem | Statement | Rests on | |", "|---|---|---|---|"]
        for t in [t for t in targets if t.get("name") in {n for n, _ in theorems}]:
            pinned = " (as expected)" if t.get("expectedStatement") and t["expectedStatement"] == t["statement"] else ""
            lines.append(f"| {code(t['name'])} | {code(t.get('statement') or 'not found')}{pinned} | "
                         f"{', '.join(map(axiom_words, t.get('axioms') or [])) or 'no axiom'} | "
                         f"{'passed' if t.get('passed') else 'failed'} |")
    if verdict == "accepted":
        lines += ["", "This says that the proofs are right. Whether the statements say what you want is for a reader to judge."]
    summary("\n".join(lines))

    output("verdict", verdict)
    output("declarations", counts.get("checked", 0) + counts.get("assumedAxiomsChecked", 0))
    output("axioms", " ".join(in_use))
    output("export-sha256", (report.get("export") or {}).get("sha256", ""))
    with group("Output of the checker"):
        tail = log if len(log) < 20000 else "...\n" + log[-20000:]
        say(re.sub(r"^(\s*)::", r"\1: :", tail, flags=re.M))
    say(f"{verdict}{': ' + reason if reason else ''}")


# ---- the command line ---------------------------------------------------------------------------------

def main(arguments):
    steps = {"prepare": prepare, "install": install, "export": export, "check": check}
    if len(arguments) != 1 or arguments[0] not in steps:
        print(f"usage: diesis_action.py {'|'.join(steps)}", file=sys.stderr)
        return 64
    try:
        return steps[arguments[0]]() or 0
    except NoVerdict as end:
        reason = str(end)
    except Exception as fault:  # A fault of the action must end as one, with its cause.
        reason = f"The action itself failed in its step '{arguments[0]}': {type(fault).__name__}: {fault}"
    output("verdict", "undecided")
    annotate(reason, "No verdict by Diesis")
    summary(f"## {HEADLINES['undecided']} by Diesis\n\nThere is no verdict. {html.escape(reason, quote=False)}")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
