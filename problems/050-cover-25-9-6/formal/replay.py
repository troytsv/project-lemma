"""Check the indexed covering bound, the complete kernel inventory and the original incidence tests."""
import argparse
from contextlib import chdir, redirect_stderr, redirect_stdout
import os
import runpy
import tempfile
import traceback
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

FORMAL = Path(__file__).resolve().parent
PROBLEM = FORMAL.parent
DRIVER_HASH = sha256(Path(__file__).read_bytes()).hexdigest()
MAP_HASH = "eff14ad5bcbac4d9084bff583de46ddf2118cb914ce55546e8aecb5820201cde"
HEADER = "PASS 4 modules, 4 direct Mathlib imports, 1 contract and 5 named alterations"
FINAL = "PASS 050 | 4 modules | 1 contract | 280 reports | 5 alterations | 2 inventories"
TESTS = ("CoverReports", "CoverOwners", "CoverReplay", "Cover2213Client", "Cover2213Check")


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def read_checked():
    def fixed(path, expected):
        if not path.is_file() or path.resolve() != path:
            raise ValueError(f"not a plain file: {path.name}")
        data = path.read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"changed input: {path.name}")
        return data

    if not __debug__ or sys.version_info < (3, 11) or not sys.flags.isolated or not sys.flags.dont_write_bytecode:
        raise ValueError("use Python 3.11+ with -I -B and without -O")
    doc = json.loads(fixed(FORMAL / "sources.json", MAP_HASH), object_pairs_hook=unique)
    for rel, value in doc["checks"].items():
        fixed(PROBLEM / rel, value)
    return doc


# Verify the local imports before loading any of their code.
read_checked()
sys.path.insert(0, str(FORMAL))
import buildproof as t
import evidence
import extra
from buildproof import require

for local_module in (t, evidence, extra):
    require(Path(local_module.__file__).resolve() == FORMAL / (local_module.__name__ + ".py"),
            "unexpected replay module")


def test_source(name):
    require(name in TESTS, "unregistered client")
    return (FORMAL / "audit" / (name + ".lean.in")).read_bytes()


def inputs():
    doc, modules = t.inventory()
    require(doc == read_checked() and t.SOURCE_MAP == MAP_HASH, "source drift")
    import referee_statements
    _, roots, claims = referee_statements.check_statement(PROBLEM)
    require(roots == ["FinalCover"] and roots[0] == doc["order"][-1], "unexpected proof root")
    require(len(claims) == 1 and claims[0]["id"] == "indexed-cover" and
            claims[0]["theorem"] == evidence.SHEET, "unexpected statement contract")
    require(set(doc["test_imports"]) == set(TESTS), "wrong audit inventory")
    evidence.reports((FORMAL / "audit/expected-axioms.txt").read_text(encoding="utf-8"))
    return doc, modules, claims


def must_fail(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise ValueError(f"{check.__name__} accepted a damaged record")


def check_shared_owner_change(direct, replayed, counts, table):
    """Two matching inventories must still fail if both name the same wrong owner."""
    good = "\nUP\tFinset.card\tMathlib.Data.Finset.Card\n"
    bad = "\nUP\tFinset.card\tMathlib.Data.Finset.Defs\n"
    for text in (direct, replayed):
        require(text.count(good) == 1 and bad not in text and
                "\nBASE\tMathlib.Data.Finset.Defs\n" in text, "missing owner control input")
    try:
        evidence.inventories(direct.replace(good, bad, 1), replayed.replace(good, bad, 1), counts, table)
    except ValueError as exc:
        if exc.args != ("changed external names or owners",):
            raise
    else:
        raise ValueError("accepted the wrong owner of Finset.card in both inventories")


def inspect(doc, claims, reader, logs, revision):
    """Use the same receipt rules for the live processes and the archived records."""
    require(set(logs) == set(TESTS) and not logs["Cover2213Client"], "wrong client inventory or log")
    counts, axioms = evidence.reader(reader, doc, claims, revision)
    require(set(axioms[evidence.SHEET]) == evidence.AXIOMS, "unexpected proof axiom set")
    table = evidence.reports(logs["CoverReports"])
    direct, replayed = logs["CoverOwners"], logs["CoverReplay"]
    checked = evidence.inventories(direct, replayed, counts, table)
    client = logs["Cover2213Check"]
    evidence.applications(client)
    # Require the readers to notice damage to an otherwise successful run.
    check_shared_owner_change(direct, replayed, counts, table)
    must_fail(evidence.reader, reader.replace("REFEREE_MODULE ", "MISSING ", 1), doc, claims, revision)
    must_fail(evidence.reader, reader.replace("Classical.choice", "sorryAx", 1), doc, claims, revision)
    must_fail(evidence.reports, logs["CoverReports"].split("\n", 1)[1])
    must_fail(evidence.inventories, direct.replace("SLOT\t", "OMIT\t", 1), replayed, counts, table)
    must_fail(evidence.inventories, direct, replayed.replace("IMPORTED_ONLY ", "LOCAL ", 1), counts, table)
    for label in evidence.NEGATIVES:
        bad = client.replace(f"{label}|same=false", f"{label}|same=true", 1)
        must_fail(evidence.applications, bad)
    return dict(declarations=counts, axioms=axioms, reports=len(table), **checked)


def referee_log(cmd, out, env):
    """Run the repository CLI in this serial driver, with Lean still isolated."""
    import formal_gate, referee, referee_statements
    script = t.SHARED / "referee_replay.py"
    require(sys.flags.isolated and sys.flags.dont_write_bytecode and sys.flags.utf8_mode,
            "use python3 -I -B -X utf8")
    log = out / "referee.log"
    argv, environ, tempdir = sys.argv, dict(os.environ), tempfile.tempdir
    saved = {m.__name__: m for m in (formal_gate, referee, referee_statements)}
    status = 0

    def set_env(values):
        for key in set(os.environ) - set(values):
            del os.environ[key]
        for key, value in values.items():
            if os.environ.get(key) != value:
                os.environ[key] = value

    # Both streams share one file, including argparse diagnostics on failure.
    with (log.open("x", encoding="utf-8", buffering=1) as stream, chdir(out),
          redirect_stdout(stream), redirect_stderr(stream)):
        try:
            sys.argv = [str(script), str(FORMAL / "theorem-contracts.json"), "--", *map(str, cmd)]
            set_env(env)
            tempfile.tempdir = env["TMPDIR"]
            # Import the referee tools afresh from the same scripts directory.
            for name in saved:
                del sys.modules[name]
            runpy.run_path(str(script), run_name="__main__")
        except SystemExit as exc:
            status = 0 if exc.code is None else exc.code
            if not isinstance(status, int):
                print(status, file=sys.stderr)
                status = 1
        except Exception:
            traceback.print_exc()
            status = 1
        finally:
            sys.modules.update(saved)
            sys.argv, tempfile.tempdir = argv, tempdir
            set_env(environ)
    text = log.read_bytes().decode("utf-8").replace("\r\n", "\n")
    require(status == 0, f"{log.name}: exit code {status}\n{text}")
    return text


def audit(build, claims):
    out = build.out
    cmd = [*build.cmd, *t.AUDIT]
    build.recheck()
    text = t.run([*cmd, PROBLEM / "Statement.lean"], out, build.env, out / "statement.log")
    require(not text, "unexpected statement diagnostics")
    env, target = extra.referee_context(build.env)
    revision = target[0] if target else "local objects; source-to-object provenance not inferred"
    reader = referee_log(cmd, out, env)
    extra.compare_receipt(target, reader)
    evidence.reader(reader, build.doc, claims, revision)
    print(reader, end="", flush=True)

    work, client = out / "checks", out / "client"
    work.mkdir()
    client.mkdir()
    logs, ledger, emitted = {}, [], {}
    for i, name in enumerate(TESTS, 1):
        # CoverOwners and CoverReplay resolve files at run time. Bind the
        # same four inputs for both, without trusting a static import scan.
        source = work / (name + ".lean")
        with source.open("xb") as stream:
            stream.write(test_source(name))
        source_hash = build.doc["checks"]["formal/audit/" + name + ".lean.in"]
        t.pinned(source, source_hash)
        log = source.with_suffix(".log")
        check = name == "Cover2213Check"
        produces = name == "Cover2213Client"
        dest = client / "Cover2213Client.olean"
        args = ["-o", str(dest)] if produces else []
        call = [*cmd, "--root=" + str(work), *args, str(source)]
        test_env = t.isolated(build.env, build.obj, [client, *build.libs]) if check else build.env
        t.objects_at(build.obj, build.objects, build.modules)
        t.objects_at(client, emitted, ["Cover2213Client"] if check else [])
        parents = {**build.objects, **emitted}
        print("TEST", i, name, flush=True)
        start = time.monotonic()
        logs[name] = t.run(call, build.obj, test_env, log)
        elapsed = round(time.monotonic() - start, 3)
        produced = {dest.name: t.digest(dest)} if produces else {}
        emitted.update(produced)
        t.objects_at(build.obj, build.objects, build.modules)
        t.objects_at(client, emitted, ["Cover2213Client"] if emitted else [])
        t.pinned(source, source_hash)
        row = dict(name=name, cmd=call, cwd=str(build.obj), path=test_env["LEAN_PATH"],
                   source=source_hash, inputs=parents, produced=produced,
                   rc=0, output=t.digest(log), elapsed=elapsed)
        ledger.append(row)
        with (out / "tests.jsonl").open("a", encoding="utf-8", newline="\n") as fp:
            print(json.dumps(row, sort_keys=True), file=fp)

    result = inspect(build.doc, claims, reader, logs, revision)
    for rec in ledger:
        t.pinned(work / (rec["name"] + ".lean"), rec["source"])
        t.pinned(work / (rec["name"] + ".log"), rec["output"])
    rows = (out / "tests.jsonl").read_text(encoding="utf-8").splitlines()
    require([json.loads(s, object_pairs_hook=unique) for s in rows] == ledger, "test ledger changed")
    build.recheck()
    t.objects_at(client, emitted, ["Cover2213Client"])
    t.pinned(out / "statement.log", sha256(b"").hexdigest())
    require((out / "referee.log").read_text(encoding="utf-8") == reader, "changed referee log")
    extra.compare_receipt(target, reader)
    return dict(result, compiled=t.digest(out / "build.jsonl"), objects=t.digest(out / "objects.json"),
                tests=t.digest(out / "tests.jsonl"), referee=t.digest(out / "referee.log"),
                compiler=t.digest(out / "compiler.json"))


def main():
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 binary")
    parser.add_argument("--packages", type=Path, default=FORMAL / ".lake/packages")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sources", action="store_true", help="check sources only")
    mode.add_argument("--cache-modules", action="store_true", help="list direct cache targets")
    mode.add_argument("--preflight", action="store_true", help="check compiler and libraries")
    mode.add_argument("--probe", type=Path, help="new directory for an isolated import check")
    mode.add_argument("--output", type=Path, help="new directory for a full replay")
    args = parser.parse_args()
    data = inputs()
    doc, modules, claims = data
    if args.cache_modules:
        print(" ".join(doc["external"]))
        return
    print(HEADER, flush=True)
    if args.sources:
        return
    packages = args.packages.resolve()
    if args.preflight:
        t.upstream(args.lean, packages, modules)
        print("PASS compiler and libraries")
        return
    path = (args.probe or args.output).resolve()
    require(not path.exists() and not path.is_relative_to(PROBLEM) and not path.is_relative_to(packages),
            "choose a fresh directory outside the paper and library cache")
    if args.probe:
        extra.early(t, modules, path, args.lean, packages)
        return
    extra.referee_context({})
    build = t.Build(args.lean, packages, path)
    build.build()
    result = audit(build, claims)
    require(inputs() == data, "inputs changed during replay")
    t.pinned(FORMAL / "replay.py", DRIVER_HASH)
    receipt = path / "receipt.json"
    t.store(receipt, dict(result, driver=DRIVER_HASH, inputs=MAP_HASH,
                          elapsed=round(time.monotonic() - start, 3)))
    print(FINAL, t.digest(receipt), flush=True)


if __name__ == "__main__":
    main()
