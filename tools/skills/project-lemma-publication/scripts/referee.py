"""Check referee statements and every kernel declaration in a compiled proof build.

Run inside the same pinned Lean environment as the paper's build. This audit
consumes its existing objects. Only the clean/sharded paper workflow establishes
the source-to-object provenance; local cached objects alone are not a rebuild.
"""

import argparse
from hashlib import sha256
import os
import re
from pathlib import Path
import subprocess
import tempfile

from formal_gate import AXIOMS, NAME, lean_source
from referee_statements import ROOT, MODEL_IMPORTS, check_statement, claim_name


def record(message):
    print(message, flush=True)
    if os.environ.get("GITHUB_ACTIONS") == "true":
        log = Path(os.environ["RUNNER_TEMP"]) / "referee-audit.txt"
        with log.open("a", encoding="utf-8") as stream:
            stream.write(message + "\n")


# Skip Lean line comments, nested block comments and quoted strings. The
# separate kernel audit catches placeholders produced by elaboration or macros.
SOURCE_TOKEN = re.compile(r'/-|-/|--|"(?:[^"\\]|\\.)*"|«[^»]*»|[^\W\d][\w\']*', re.S)


def source_has_sorry(text):
    index = 0
    depth = 0
    while match := SOURCE_TOKEN.search(text, index):
        token = match[0]
        index = match.end()
        if token == "/-":
            depth += 1
        elif token == "-/" and depth:
            depth -= 1
        elif depth and token.startswith(('"', "«")):
            # Quotes inside a comment do not suppress its closing delimiter.
            index = match.start() + 1
        elif depth:
            continue
        elif token == "--":
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif token in {"sorry", "«sorry»"}:
            return True
    return False


def source_digest(path):
    return sha256(path.read_bytes()).hexdigest()


def module_sources(problem):
    formal = problem / "formal"
    sources = {}
    paths = []
    for root, dirs, files in os.walk(formal):
        dirs[:] = sorted(folder for folder in dirs if not folder.startswith("."))
        paths.extend(Path(root) / file for file in files if file.endswith(".lean"))
    for path in sorted(paths):
        relative = path.relative_to(formal)
        if problem.name.startswith("001-") and relative.as_posix() in {
            "Audit.lean", "AuditL14.lean", "Challenge.lean",
        }:
            # Historic elaboration-only checks and the intentionally unfinished challenge.
            continue
        parts = relative.with_suffix("").parts
        if parts[0] in {"upstream007", "upstream010"}:
            parts = parts[1:]
        name = ".".join(parts)
        if not NAME.fullmatch(name) or name in sources:
            raise ValueError(f"invalid or duplicate module {name}: {path}")
        sources[name] = path
    return sources


def run_lean(command, source, *, env=None):
    with tempfile.TemporaryDirectory(prefix="lemma-referee-") as directory:
        path = Path(directory) / "PublicationGate.lean"
        path.write_text(source, encoding="utf-8")
        result = subprocess.run([*command, str(path)], capture_output=True, env=env,
                                encoding="utf-8", errors="replace")
    if result.returncode:
        raise ValueError(f"Lean referee check failed ({result.returncode})\n"
                         f"{result.stdout}{result.stderr}")
    return result.stdout


def audit_source(modules, forbidden_modules):
    lines = ["import Lean", *(f"import {name}" for name in modules), ""]
    lean_names = ", ".join("`" + name for name in modules)
    allowed = ", ".join("`" + name for name in sorted(AXIOMS))
    forbidden = ", ".join("`" + name for name in forbidden_modules)
    lines.extend([
        "set_option warningAsError true",
        "set_option maxHeartbeats 0",
        "open Lean in",
        "run_cmd do",
        "  let env ← getEnv",
        f"  let allowed := [{allowed}]",
        f"  let forbidden : List Name := [{forbidden}]",
        "  for mod in forbidden do",
        "    if (env.getModuleIdx? mod).isSome then",
        "      throwError \"excluded exercise imported: {mod}\"",
        f"  for mod in [{lean_names}] do",
        "    let some idx := env.getModuleIdx? mod | throwError \"missing compiled module {mod}\"",
        "    let some data := env.header.moduleData[idx]? | throwError \"missing kernel data for {mod}\"",
        "    for decl in data.constNames do",
        "      unless (env.find? decl).isSome do",
        "        throwError \"missing kernel declaration {decl} in {mod}\"",
        "      let used ← collectAxioms decl",
        "      let unexpected := used.filter (fun name => !allowed.contains name)",
        "      unless unexpected.isEmpty do",
        "        throwError \"{mod}/{decl}: disallowed axioms {unexpected}\"",
        '    logInfo m!"REFEREE_MODULE {mod} {data.constNames.size}"',
    ])
    return "\n".join(lines) + "\n"


def audit_modules(sources, command, *, build_dir, env=None, batch_size=None, forbidden_modules=()):
    if not sources:
        raise ValueError("referee audit requires at least one compiled paper module")
    modules = sorted(sources)
    record(f"REFEREE_REVISION {os.environ.get('GITHUB_SHA', 'local objects; source-to-object provenance not inferred')}")
    record("ALLOWED_AXIOMS " + " ".join(sorted(AXIOMS)))
    for name in modules:
        if not NAME.fullmatch(name):
            raise ValueError(f"invalid module name: {name}")
        obj = build_dir.joinpath(*name.split(".")).with_suffix(".olean")
        if not obj.is_file():
            raise ValueError(f"missing compiled module {name}: {obj}")
        source = sources[name]
        text = source.read_text(encoding="utf-8-sig")
        if source_has_sorry(text):
            raise ValueError(f"proof placeholder in {source}")
        try:
            label = source.relative_to(ROOT).as_posix()
        except ValueError:
            label = f"generated/{source.name}"
        record(f"MODULE {name} | {label} | sha256={source_digest(source)}")
        # A module-system file's private section must be available to the
        # non-module audit import, including unreachable helper declarations.
        if any(line.strip() == "module" for line in text.splitlines()):
            if not Path(str(obj) + ".private").is_file():
                raise ValueError(f"missing private kernel data for {name}: {obj}.private")
    batch_size = batch_size or len(modules)
    total = 0
    for start in range(0, len(modules), batch_size):
        batch = modules[start:start + batch_size]
        reports = run_lean(command, audit_source(batch, forbidden_modules), env=env)
        received = {}
        for line in reports.splitlines():
            if line.startswith("REFEREE_MODULE "):
                _, name, count = line.split()
                if name in received:
                    raise ValueError(f"duplicate declaration report: {name}")
                received[name] = int(count)
        if set(received) != set(batch):
            raise ValueError(f"missing or unexpected declaration reports: {sorted(set(batch) ^ received.keys())}")
        total += sum(received.values())
        record(reports.rstrip())
    record(f"PASS module axiom audit | {len(modules)} modules | {total} kernel declarations")


def parse_axiom_reports(output):
    reports = {}
    pattern = r"^'([^\r\n]+?)' (?:depends on axioms:\s+\[([^\]]*)\]|does not depend on any axioms)$"
    for name, raw in re.findall(pattern, output, re.MULTILINE):
        if name in reports:
            raise ValueError(f"duplicate axiom report for {name}")
        used = {part.strip() for part in raw.split(",")} if raw else set()
        if unexpected := used - AXIOMS:
            raise ValueError(f"{name}: disallowed axioms {', '.join(sorted(unexpected))}")
        reports[name] = used
    return reports


def check_contract_file(problem, command, *, env=None, only_module=None):
    statement, proof_imports, claims = check_statement(problem)
    statement_imports = MODEL_IMPORTS.get(problem.name[:3], proof_imports)
    if only_module:
        if only_module not in proof_imports:
            raise ValueError(f"unregistered generated contract module: {only_module}")
        proof_imports = [only_module]
        claims = [claim for claim in claims if f".{only_module}." in claim["theorem"]]
        if len(claims) != 2:
            raise ValueError(f"expected precisely two statement contracts for {only_module}")
    imports = list(dict.fromkeys([*statement_imports, *proof_imports]))
    source = statement.read_text(encoding="utf-8")
    if source_has_sorry(source):
        raise ValueError(f"proof placeholder in {statement}")
    if problem.name[:3] in MODEL_IMPORTS and not only_module:
        run_lean(command, source, env=env)
    first_import = f"import {statement_imports[0]}\n"
    extra = ["Lean", *(m for m in proof_imports if m not in statement_imports)]
    source = source.replace(first_import, "\n".join(f"import {m}" for m in extra) + "\n" + first_import, 1)
    linked = [dict(claim, type=f"RefereeStatement.{claim_name(claim)}") for claim in claims]
    contract_checks = lean_source(imports, linked).split("set_option warningAsError true", 1)[1]
    results = run_lean(command, source + "\nset_option warningAsError true" + contract_checks, env=env)
    # Match every #print axioms report, including the exported propositions.
    record(f"STATEMENT {statement.relative_to(ROOT).as_posix()} | sha256={source_digest(statement)}")
    reports = parse_axiom_reports(results)
    for index, claim in enumerate(claims):
        for name in (claim["theorem"], f"LemmaPublicationGateExpected{index}"):
            if name not in reports:
                raise ValueError(f"missing axiom report for {name}")
            record(f"{claim['id']} | {name} | axioms: {', '.join(sorted(reports[name])) or 'none'}")
    if len(reports) != 2 * len(claims):
        raise ValueError("unexpected axiom reports in statement check")
    record(f"PASS statement contracts | {len(claims)} exact theorem types")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("--build-dir", type=Path, required=True,
                        help="directory of already compiled paper objects")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    try:
        problem = args.problem.resolve()
        if problem.name.startswith(("002-", "005-")):
            raise ValueError("use this paper's sharded/generated replay for full source coverage")
        build_dir = args.build_dir.resolve()
        roots = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build_dir), *roots]))
        command = [args.lean, "-j1"]
        version = subprocess.check_output([args.lean, "--version"], encoding="utf-8").strip()
        if "version 4.36.0," not in version:
            raise ValueError(f"expected pinned Lean 4.36.0, found {version}")
        print(f"Compiled-object audit | {version}", flush=True)
        audit_modules(module_sources(problem), command, build_dir=build_dir, env=env,
                      forbidden_modules=("Challenge",) if problem.name.startswith("001-") else ())
        check_contract_file(problem, command, env=env)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"Referee gate blocked: {exc}\n")


if __name__ == "__main__":
    main()
