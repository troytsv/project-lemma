"""Exact statements, negative controls, dependency checks and shared referee gate."""
from contextlib import redirect_stdout
import json
from pathlib import Path
import re
import sys

from proof_build import AXIOMS, run
from proof_inputs import (HERE, FIXED_ROOTS, ROOTS, SCRIPTS, checked_json,
                          closure, file_hash, graph, output, require)


CONTRACTS = "2cdc0c9badde96481c918e2c9f910385c0456456b2ad7e45b2c2dec9345f5fa9"
CHANGES = "0d8a803c60444d232ebb5f3d4e70736a74207403368451e095b37ed59cbe5bf5"
ENTRY = "b25f51c3cf2ba790f933ebfd73760d0ec3d058ac9e5a62a51c675a7cfb8fd750"
FIXED_NAMES = ("PosetReplies.", "CheckBlind.", "IntervalReplies.", "Fixed.", "Physical.")
LINKS = {
    "fixed": ("CheckBlind.raw CheckBlind.second CheckBlind.ray CheckBlind.involution",
              "CheckBlind.bridge Fixed.choose Fixed.blind"),
    "orders": ("IntervalReplies.pairs IntervalReplies.two_moves",
               "PosetReplies.fixed_pairs PosetReplies.minimal_layers PosetReplies.two_rounds "
               "IntervalReplies.strategy IntervalReplies.terminates CheckBlind.bridge Fixed.same"),
    "classification": (
        "CheckEvery.raw Interval.Atlas.resolution Interval.Atlas.moves CheckCaps.raw "
        "CheckMenu.raw CheckMenu.four CheckMenu.examples",
        "Interval.Atlas.complete Interval.Atlas.sharp Interval.Atlas.boundary "
        "Interval.Atlas.finalBoard Interval.eightOdd Eight29.cut639 CheckSix.law CheckLarge.law "
        "CheckGrowing.law CheckOddOffsets.law CheckEven.exactTwo CheckCoast.blocked "
        "Interval.Rotor.noFour Physical.equiv Physical.monoid JournalSix.conjecture81 "
        "Interval.Atlas.caps Interval.Atlas.uniform Interval.Picks.original Interval.Picks.budget"),
    "boundary": ("CheckStrand.raw CheckStrand.endpoints CheckStrand.enumerate CheckRayLengths.raw",
                 "Interval.Strand.bridge Interval.Strand.lower Interval.Strand.upstairs CheckTail.transfer"),
}


def altered(claim, old, new, name):
    text = claim["type"]
    require(old and new and old != new and text.count(old) == 1, f"invalid change {name}")
    return dict(claim, id=name, type=text.replace(old, new))


def controls(claims, fixed):
    changes = checked_json(HERE / "alterations.json", CHANGES)
    require(changes.keys() == {r["id"] for r in claims}, "alteration coverage differs")
    primary = []
    for r in claims:
        if fixed and not r["theorem"].startswith(FIXED_NAMES):
            continue
        primary.append(altered(r, *changes[r["id"]], r["id"]))
        if r["id"] == "odd-multiplicity":
            # The first edit is detectable by type although odd sizes skip 3c.
            # This edit also admits the preceding odd size, with different wins.
            primary.append(altered(r, "3*c+1 ≤ a", "3*c ≤ a+1", "earlier-odd-size"))
    all_entries = checked_json(HERE / "audit/entry-controls.json", ENTRY)
    require(set(all_entries) == set(ROOTS[:-1]), "entry controls differ")
    require(sum(len(v["changes"]) for v in all_entries.values()) == 125, "entry edit count")
    entries = []
    ids = [r["id"] for r in primary]
    originals = {r["theorem"] for r in claims}
    for module, row in all_entries.items():
        if fixed and module != "ReadBlind":
            continue
        ident = "entry-" + module[4:].lower()
        theorem = "Check" + module[4:] + ".raw"
        require(theorem in originals and row["opens"][0] == theorem.split(".")[0], module)
        correct = {"id": ident, "theorem": theorem, "type": row["type"]}
        edits = [altered(correct, *pair, f"{ident}-{i:02d}")
                 for i, pair in enumerate(row["changes"], 1)]
        require(len({r["type"] for r in edits}) == len(edits), f"duplicate edit {module}")
        entries.append((row["opens"], correct, edits))
        ids.extend(r["id"] for r in edits)
    require(len(set(ids)) == len(ids), "duplicate mutation ID")
    return primary, entries


def select(formal, pins, fixed):
    scripts = formal.parents[2] / SCRIPTS
    sys.path.insert(0, str(scripts))
    import formal_gate
    import referee
    import referee_statements
    for tool in (formal_gate, referee, referee_statements):
        require(Path(tool.__file__).parent == scripts, "unexpected referee script location")
    require(formal_gate.AXIOMS == AXIOMS, "unexpected axiom allowlist")
    require(file_hash(formal / "theorem-contracts.json") == CONTRACTS, "contract inventory differs")
    problem = formal.parent
    _, imports, claims = referee_statements.check_statement(problem)
    require(imports == ROOTS and len(claims) == 82, "incomplete proof inventory")
    sources = referee.module_sources(problem)
    require(pins.keys() == sources.keys(), "referee source set differs")
    primary, entries = controls(claims, fixed)
    if fixed:
        # The full public Statement has already been checked for exact rendering.
        # Derive the smaller reader exercise outside its directory.
        imports = FIXED_ROOTS
        selected = closure(graph(pins), imports)
        pins = {n: r for n, r in pins.items() if n in selected}
        claims = [r for r in claims if r["theorem"].startswith(FIXED_NAMES)]
        problem = formal.parents[2] / "partial" / "problems" / problem.name
        (problem / "formal").mkdir(parents=True)
        data = json.dumps(dict(imports=imports, claims=claims), ensure_ascii=False)
        output(problem / "formal/theorem-contracts.json", data.encode())
        output(problem / "Statement.lean", referee_statements.render(problem, imports, claims).encode())
        referee_statements.check_statement(problem)
    return problem, pins, imports, claims, primary, entries


def dependency_check(cmd, work, pins, imports, claims):
    """Check every declaration in one environment and split the large proof walks."""
    target = work / "dependencies"
    target.mkdir()
    # The first pass sees even duplicate names across the two large closures.
    # Reuse its environment for the two short dependency walks.
    batches = {"all" if imports == ROOTS else "fixed": (imports, ["fixed", "orders"])}
    if imports == ROOTS:
        batches["classification"] = (["ReadEvery", "ReadCaps", "ReadMenu"], ["classification"])
        batches["boundary"] = (["ReadStrand", "ReadRayLengths"], ["boundary"])
    def lean_names(names):
        return "[" + ", ".join(chr(96) + n for n in names) + "]"
    deps = graph(pins)
    template = (HERE / "audit/Closure.lean.in").read_text(encoding="utf-8")
    advertised = {r["theorem"] for r in claims}
    available, counts = set(), {}
    for group, (roots, labels) in batches.items():
        local = target / group
        local.mkdir()
        modules = closure(deps, roots)
        output(local / "modules.txt", ("\n".join(sorted(modules)) + "\n").encode())
        calls = []
        for label in labels:
            starts, required = (lean_names(v.split()) for v in LINKS[label])
            calls.append(f'  checkLinks "{label}" {starts} {required}')
        code = template.replace("$IMPORTS", "\n".join("import " + n for n in roots))
        code = code.replace("$LINKS", "\n".join(calls))
        code = code.replace("$CONTRACTS", lean_names(sorted(advertised)))
        output(local / "Closure.lean", code.encode())
        text = run([*cmd, "Closure.lean"], local, local / "closure.log")
        seen = set()
        tail = []
        for line in text.splitlines():
            if line.startswith("module "):
                _, name, reported = line.split()
                require(name not in seen and counts.setdefault(name, int(reported)) == int(reported),
                        f"{group}: duplicate or inconsistent module count {name}")
                seen.add(name)
            elif line.startswith("provides "):
                available.add(line.split()[1])
            else:
                tail.append(line)
        require(seen == modules, f"{group}: missing module counts")
        entries = sum(counts[n] for n in modules)
        require(len(tail) == len(labels)+1 and re.fullmatch(
            rf"checked {len(modules)} modules {entries} entries \d+ repeats \d+ variants \d+ compiler helpers",
            tail[0]), f"{group}: unexpected dependency summary {tail[:3]}")
        for label, line in zip(labels, tail[1:], strict=True):
            require(re.fullmatch(rf"links {label} [1-9]\d* declarations in [1-9]\d* modules", line),
                    f"missing proof links for {label}")
        print(group, *tail, sep="\n", flush=True)
    require(available == advertised, f"uncovered contracts {available ^ advertised}")
    require(counts.keys() == pins.keys(), "import groups do not cover this scope")
    total = sum(counts.values())
    output(target / "closure.log", f"checked {len(pins)} modules {total} declarations\n".encode())
    output(target / "counts.json", json.dumps(counts, sort_keys=True).encode())
    return counts


def check_diagnostics(text, expected):
    require(text.splitlines() == expected, f"unexpected negative diagnostics\n{text[:1400]}")


def comparisons(cmd, work, imports, groups, name, negative):
    import formal_gate
    lines = ["import Lean", *("import " + n for n in imports), "", "set_option warningAsError true"]
    markers = []
    for j, (opens, specs) in enumerate(groups):
        namespace = f"EditGroup{j}"
        lines.append("namespace " + namespace)
        lines.extend("open " + item for item in opens)
        body = formal_gate.lean_source(imports, specs).split("set_option warningAsError true", 1)[1]
        index = 0
        for line in body.splitlines():
            if line.startswith("#print ") or negative and line.startswith("example "):
                continue
            if line.startswith("run_cmd "):
                markers.append((len(lines)+1, specs[index]))
                index += 1
            lines.append(line)
        require(index == len(specs), "comparison count")
        lines.append("end " + namespace)
    file = name + ".lean"
    output(work / file, ("\n".join(lines) + "\n").encode())
    text = run([*cmd, file], work, work / (name + ".log"), int(negative))
    if not negative:
        require(not text, f"entry type check produced diagnostics: {text[:500]}")
        return
    expected = [f"{file}:{n}:0: error: {spec['theorem']} does not have the independently specified proposition"
                for n, spec in markers]
    check_diagnostics(text, expected)
    return [dict(id=spec["id"], theorem=spec["theorem"], file=file, line=line)
            for line, spec in markers]


def negative_checks(cmd, work, imports, primary, entries):
    comparisons(cmd, work, imports, [(op, [ok]) for op, ok, _ in entries], "Entries", False)
    rows = comparisons(cmd, work, imports, [([], primary)], "ChangedTypes", True)
    # Keep the number of compiler errors in each file below the diagnostic limit.
    for start in range(0, len(entries), 3):
        cases = [(op, edits) for op, _, edits in entries[start:start+3]]
        rows.extend(comparisons(cmd, work, imports, cases, f"EntryChanges{start//3}", True))
    total = len(primary) + sum(len(group[2]) for group in entries)
    require(len(rows) == total, "missing control result")
    output(work / "negative.json", (json.dumps(rows, indent=2) + "\n").encode())
    print(f"Rejected {len(primary)} altered contract types and {total-len(primary)} entry changes "
          "at the intended comparisons.", flush=True)
    return total


def referee_checks(cmd, work, formal, objects, selected, counts):
    import formal_gate
    import referee
    problem, pins, imports, claims, _, _ = selected
    sources = {n: formal / (n + ".lean") for n in pins}
    require(set(objects.rglob("*.olean")) == {objects / (n + ".olean") for n in pins},
            "compiled/source module coverage mismatch")
    text = run([*cmd, problem / "Statement.lean"], work, work / "statement.log")
    require(not text, f"statement diagnostics: {text[:500]}")
    log = work / "referee.log"
    with log.open("x", encoding="utf-8") as stream, redirect_stdout(stream):
        formal_gate.audit(problem / "formal/theorem-contracts.json", cmd)
        referee.audit_modules(sources, cmd, build_dir=objects, batch_size=384)
        referee.check_contract_file(problem, cmd)
    result = log.read_text(encoding="utf-8")
    reported = re.findall(r"^REFEREE_MODULE (\w+) (\d+)$", result, re.M)
    require(len(reported) == len(counts) and {n: int(v) for n, v in reported} == counts,
            "referee declaration counts differ from the import closures")
    marker = f"PASS module axiom audit | {len(pins)} modules | {sum(counts.values())} kernel declarations"
    statements = f"PASS statement contracts | {len(claims)} exact theorem types"
    require(result.count(marker) == result.count(statements) == 1, "referee summary differs")
    require(result.count(" | axioms:") == 4*len(claims), "missing axiom reports")
    print(marker, statements, sep="\n", flush=True)


def audit(cmd, work, formal, objects, selected):
    _, pins, imports, claims, primary, entries = selected
    # No compiler is active while all roots and their imports are checked.
    cmd = [*cmd, "-M12288" if sys.platform == "linux" else "-M7200"]
    counts = dependency_check(cmd, work, pins, imports, claims)
    referee_checks(cmd, work, formal, objects, selected, counts)
    output(work / "ReplyTests.lean", (HERE / "audit/ReplyTests.lean.in").read_bytes())
    require(not run([*cmd, "ReplyTests.lean"], work, work / "reply-tests.log"),
            "unexpected fixed-response test output")
    return negative_checks(cmd, work, imports, primary, entries)
