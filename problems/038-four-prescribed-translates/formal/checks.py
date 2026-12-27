"""Strict acceptance checks for fresh kernel and statement reports."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
import os
import re

from lean_tools import PROBLEM, ROOT, digest, require

AXIOMS = {"Classical.choice", "propext", "Quot.sound"}


def canonical(data):
    return (json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")


def fingerprint(data):
    return sha256(canonical(data)).hexdigest()


def reports(text):
    # Lean can wrap an axiom list. Consume every character and every report.
    result = {}
    pos = 0
    pattern = re.compile(
        r"'([A-Za-z_][A-Za-z'_0-9.]*)'\s+(?:depends on axioms:\s*\[([^\]\[]+)\]|does not depend on any axioms)"
        r"(?=\s|\Z)\s*")
    while pos < len(text):
        m = pattern.match(text, pos)
        require(m is not None, f"unexpected axiom report at {pos}: {text[pos:pos+112]}")
        name, xs = m.groups()
        values = [x.strip() for x in xs.split(",")] if xs is not None else []
        require(name not in result and len(values) == len(set(values)) and set(values) <= AXIOMS, (name, values))
        result[name] = sorted(values)
        pos = m.end()
    require(result, "no axiom reports")
    return result


def expect_failure(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ValueError(f"adverse check passed unexpectedly in {f.__name__}")


def check_changes(text, wants):
    # The header and the reported expression belong to the same application.
    # A line hidden in another error, a warning, or a timeout is never a success.
    pieces = re.split(r"(?m)^Alterations\.lean:(\d+):2: error: Type mismatch\n", text)
    require(not pieces[0] and len(pieces) == 1 + 2 * len(wants) and wants, "application count")
    require(len(re.findall(r"\.lean:\d+:\d+:|(?:error|warning|information):", text)) == 2 * len(wants),
            "extra, merged or malformed diagnostic")
    for number, (line, target, tag) in enumerate(wants):
        seen = pieces[2 * number + 1]
        detail = pieces[2 * number + 2]
        require(seen == str(line), (tag, seen, line))
        require(detail.count("\nhas type\n") == detail.count("\nbut is expected to have type\n") == 1,
                ("merged mismatch", tag))
        require(re.fullmatch(r"  @?" + re.escape(target) +
                             r"(?:\.\{[^{}\n]+\})?\nhas type\n[\s\S]+?\nbut is expected to have type\n"
                             + r"  Alter" + str(number) + r"\s*", detail),
                (tag, target, detail[:145], detail[-100:]))


def check_referee(text, pins, claims, declarations, revision=None):
    lines = text.splitlines()
    n = len(claims) * 2
    require(pins.keys() == declarations.keys() and n > 0, "referee dimensions")
    direct, linked = lines[:n], lines[-n-1:-1]
    require(len(linked) == len(direct) == n and linked == direct, "raw and linked axiom reports differ")
    for i, claim in enumerate(claims):
        for line, name in zip(direct[2*i:2*i+2], [claim["theorem"], f"LemmaPublicationGateExpected{i}"], strict=True):
            prefix = f"{claim['id']} | {name} | axioms: "
            require(line.startswith(prefix), f"missing {name}")
            value = line[len(prefix):]
            names = value.split(", ")
            require(value == "none" or (names == sorted(set(names)) and set(names) <= AXIOMS), line)
    if revision is None:
        revision = os.environ.get("GITHUB_SHA", "local objects; source-to-object provenance not inferred")
    middle = [f"REFEREE_REVISION {revision}", "ALLOWED_AXIOMS " + " ".join(sorted(AXIOMS))]
    label = PROBLEM.relative_to(ROOT).as_posix()
    for name in sorted(pins):
        middle.append(f"MODULE {name} | {label}/formal/{name}.lean | sha256={pins[name]}")
    for name in sorted(pins):
        middle.append(f"REFEREE_MODULE {name} {declarations[name]}")
    middle.extend([f"PASS module axiom audit | {len(pins)} modules | {sum(declarations.values())} kernel declarations",
                   f"STATEMENT {label}/Statement.lean | sha256={digest(PROBLEM/'Statement.lean')}"])
    require(lines[-1] == f"PASS statement contracts | {len(claims)} exact theorem types",
            "missing referee conclusion")
    require(lines[n:-n-1] == middle, "compiled declaration numbers, names, sheet or provenance changed")


def closure(text):
    imports, counts, entries = {}, Counter(), {}
    rows = text.splitlines()
    for row in rows[:-1]:
        key, data = row.split(" ", 1)
        if key == "INPUT":
            m, local = json.loads(data)
            require(m not in imports and len(local) == len(set(local)), m)
            imports[m] = local
        else:
            require(key == "LOCAL", key)
            m, name, kind, deps = json.loads(data)
            require(m in imports and (m, name) not in entries and len(deps) == len(set(deps)), (m, name))
            entries[m, name] = (kind, tuple(sorted(deps)))
            counts[m] += 1
    total, n, names, outside = rows[-1].split()
    require(total == "TOTAL" and int(n) == len(entries) and int(names) == len({x for _, x in entries}) and
            int(outside) > 0, "closure totals")
    require(counts.keys() == imports.keys(), "missing module data")
    records = [(m, name, *entries[m, name]) for m, name in sorted(entries)]
    return counts, entries, fingerprint([imports, records, int(outside)])


def component(text):
    counts, listed, deps = {}, set(), {}
    for row in text.splitlines():
        key, name, value = row.split(" ", 2)
        if key == "REFEREE_MODULE":
            require(name not in counts and value.isdigit(), row)
            counts[name] = int(value)
        elif key == "LISTED":
            require((name, value) not in listed, row)
            listed.add((name, value))
        else:
            require(key == "LINK" and name not in deps, row)
            deps[name] = tuple(sorted(value.split(","))) if value else ()
    require(counts and Counter(m for m, _ in listed) == counts, "component coverage")
    require({name for _, name in listed} == deps.keys(), "component links")
    entries = {(m, name): (None, deps[name]) for m, name in listed}
    return counts, entries, fingerprint([counts, sorted(listed), deps])


def union(graphs):
    counts, entries, owners, deps, thms = {}, {}, defaultdict(set), {}, set()
    for group, (sizes, rows, _) in graphs.items():
        for mod, size in sizes.items():
            require(counts.setdefault(mod, size) == size, (group, mod))
        for (mod, name), (kind, edges) in rows.items():
            require(deps.setdefault(name, edges) == edges, ("edge disagreement", group, mod, name))
            owners[name].add(mod)
            if kind == "theorem":
                thms.add(name)
            key = (mod, name)
            if kind is not None:
                require(entries.get(key) in (None, kind), (mod, name))
                entries[key] = kind
    require(Counter(m for ms in owners.values() for m in ms) == counts, "lost declarations")
    duplicate = {name: ms for name, ms in owners.items() if len(ms) > 1}
    require(duplicate == {"AbelianFour.square.eq_1": {"FourForward", "FourFibresFree", "FourFibresEight"}},
            ("repeated equation records", duplicate))
    require(deps["AbelianFour.square.eq_1"] == ("AbelianFour.square",), "unexpected equation")
    require(all(set(edges) <= owners.keys() for edges in deps.values()), "incomplete local graph")
    return counts, deps, thms


def reach(edges, root):
    seen, todo = set(), [root]
    while todo:
        key = todo.pop()
        require(key in edges, key)
        if key not in seen:
            seen.add(key)
            todo.extend(edges[key])
    return seen

def coverage(graphs, targets, sizes):
    counts, edges, proved = union(graphs)
    require(counts == sizes, "global and component declaration tables differ")
    require(all(t in edges for t in targets), "unlisted target")
    for target in targets:
        if ".Checked." in target:
            real = target.replace(".Checked.", ".")
            require(target in proved and real in proved and real in edges[target], ("wrapper", target))
    paths = {"sum_bound": "Rows.no_three Rows.no_both Rows.private_entry Rows.dense_count",
             "integer_sum": "sum_bound free_integers",
             "connected_excess": "grow Peels.lower sum_bound Rows.dense_count",
             "tree_count": "connected_excess row_total sums_total covered distinct_parts",
             "two_representatives": "sum_bound"}
    for key, needed in paths.items():
        actual = reach(edges, "AbelianTriple." + key)
        require({"AbelianTriple." + s for s in needed.split()} <= actual, key)
    q = "AbelianFour.Stability."
    r = q + "Recognition."
    def joint(key,names,others=()):
        here=reach(edges, q+"Joint."+key)
        needs={q+t for t in names.split()} | set(others)
        require(needs<=here,(key,needs-here))
        require(q+"gap44" not in here,key+" used fallback")
    for key in ("floor_bound","five_shifts","gap","expansion","must_plane","only_empty","greatest","stability"):
        joint(key,"",["AbelianTriple.sum_bound","AbelianTriple.Rows.no_three"])
    for key in ("gap","expansion","must_plane","only_empty","greatest","stability"):
        joint(key,"rectangle_gap long_count small_gap odd_bound budgets nonrectangle_gap "
                "separate_gap simultaneous tally cycle_pays fork_pays Fund.triple Pay.same "
                "path_exclusion target_exclusion sharp_budget Joint.five_shifts five_gap Five.five_exact")
    for key in ("on_plane","stability","greatest"):
        joint(key,"canonical wholeCrosses mem_wholeCrosses plane_crosses keep_crosses plane_retain "
                "FibreStep.plane_capacity FibreStep.discard_small FibreStep.Retains.join",
                ["AbelianFour.quotient_iff","AbelianFour.actual_quotient"])
    joint("stability","Joint.must_plane Joint.on_plane")
    joint("greatest","Joint.on_plane Joint.only_empty")
    joint("five_shifts","five_gap Five.five_exact Five.pair_loss Five.twice_cost Five.once_cost")
    for key in ("exact_cost","sharp","empty_boundary"):
        joint(key,"Level.sharp_family Level.stack Level.Below.free_union Joint.fixed")

    def recognition(key,must,stable="",others=()):
        here=reach(edges, r+key)
        needs={r+t for t in must.split()}|{q+t for t in stable.split()}|set(others)
        require(needs<=here,(key,needs-here))
        require(q+"gap44" not in here,key+" used fallback")
        return here
    for key in ("outside","trigger","excess_trigger"):
        branch=recognition(key,"separated census inverse room Mark.same Mark.no_cycle Transfer "
                "assign refine_fork first_alone absent_slot live_slot partner_not_full at_most_one "
                "rectangle_singletons tiny_gap long_singletons place_card place_of_change "
                "seven_occupied nine_occupied singleton_balance",
                "sharp_budget small_gap rows_le_edges edge_odd budgets separate_of_not_rectangle",
                ["AbelianTriple.sum_bound","AbelianTriple.Rows.no_three"])
        require(q+"Joint.gap" not in branch,"replaced five-per-singleton proof")
    for key in ("square_pass","trigger","excess_trigger","recovery","exact_family","twenty","twenty_four"):
        recognition(key,"pass_eq full_cross include_eq loss keep_full mem_survivors singles survivors",
                "canonical keep_crosses plane_crosses plane_retain mem_wholeCrosses",
                ["AbelianFour.two_missing","AbelianFour.quotient_iff","AbelianFour.actual_quotient"])
    recognition("excess_trigger","trigger","Joint.five_shifts five_gap")
    recognition("recovery","square_pass squareTest test_correct recover","Joint.only_empty")
    recognition("no_singletons","singleton_bound singleton_balance singles","budgets")
    recognition("filter_alone","survivors squareTest recover")
    recognition("empty_board","survivors singles recover")
    for key in ("exact_family","twenty","twenty_four"):
        recognition(key,"exact_family square_pass singleton_bound tower arms board Q recover",
                "Level.Below.grow Level.Below.free_union FibreStep.discard_small FibreStep.Retains.join")
    return len(edges)


def detect_counterfeits():
    ok = "'AbelianFour.grid' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    folded = ok.replace(": [", ":\n  [").replace(", Quot", ",\n    Quot")
    require(reports(folded) == reports(ok) == {"AbelianFour.grid": sorted(AXIOMS)}, "folded report")
    for altered in (ok + folded, ok + folded.split("[", 1)[0], ok.replace("Quot.sound", "Quot.soundX"),
                    ok.replace("grid", "grid.{u}"), ok + "warning: truncated"):
        expect_failure(reports, altered)
    name = "AbelianFour.Stability.Recognition.Checked.singleton_bound"
    wants = [(13, name, "remove-free-S"), (23, name, "remove-free-T")]
    valid = "".join(f"Alterations.lean:{i}:2: error: Type mismatch\n  {t}\nhas type\n  P\n"
                    f"but is expected to have type\n  Alter{j}\n" for j, (i,t,_) in enumerate(wants))
    check_changes(valid, wants)
    merged = valid.replace("  P\n", "  P\nbut is expected to have type\n  Alter9\n  @Wrong\nhas type\n  Q\n", 1)
    for bad in (merged, valid.replace(":23:", ":13:"), valid.replace("Alter0\n", "Alter0 "),
                valid.replace("Alter1", "Alter10"), valid.replace(name, name+"s"),
                valid + "timeout\n", valid.replace("Type mismatch", "unknown identifier"),
                valid.replace("P\n", "P Alterations.lean:99:0: warning: folded\n")):
        expect_failure(check_changes, bad, wants)
