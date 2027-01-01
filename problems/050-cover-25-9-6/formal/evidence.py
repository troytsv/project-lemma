"""Read the independent import, replay and referee records for the indexed cover."""
from collections import Counter, deque
from hashlib import sha256
import re

from buildproof import FORMAL, PROBLEM, ROOT, digest, require

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREM = "Assembly2213.covering_2213"
SHEET = "Paper050.indexed_cover"
REDUCTION = "Assembly2213.no_small_cover_from_local_balance"
PAID = "Assembly2213.Final.all_local_paid"
NEGATIVES = ("weaker", "injective", "fitEverywhere", "outside", "conditional")
APPLICATIONS = ("literal", "levelZero", "numbered", "switch")
ARITHMETIC = (
    "Walks.control", "_private.FinalCover.0.Walks.cert", "LocalCost.grid",
    "LocalCost.midTail_grid", "LocalCost.noSmallGrid", "LocalCost.smallGrid1",
    "LocalCost.smallGrid2", "LocalCost.largeGrid", "LocalCost.credit_early", "LocalCost.mix_rates",
)
# The pre-specialization proof, including every generated declaration. The
# digest covers sorted UTF-8 SLOT lines with their tab separators and final LF.
ORIGINAL_SLOTS = "aff5383b756a3e7922e46641a16de3a3e1c930a052ffc1e1dcdeedbcf9203abb"
# Sort complete BASE and UP lines by Unicode code point. Hash the original
# tabs and one LF per row as UTF-8. This binds both the imported modules
# and the owners of all direct external references.
LIBRARY_NAMES = "a0386639bb8f5caa4acecb0fcf0a348f6021a1b862cd2d95e57a47fbab9d4b20"
COUNTS = {"CoverFaces": 6, "JohnsonSquares": 23, "FaceKernels": 17, "FinalCover": 2232}
REACHED = {"CoverFaces": 6, "JohnsonSquares": 19, "FaceKernels": 8, "FinalCover": 1996}


def reader(text, doc, claims, revision):
    """Read every line of the directory audit and both runs of the type check."""
    lines = iter(text.splitlines())

    def take(expected):
        require(next(lines, None) == expected, f"missing referee record {expected}")

    def reports():
        result = {}
        for i, row in enumerate(claims):
            for q in (row["theorem"], f"LemmaPublicationGateExpected{i}"):
                prefix = f"{row['id']} | {q} | axioms: "
                record = next(lines, "")
                value = record.removeprefix(prefix)
                names = [] if value == "none" else value.split(", ")
                require(record.startswith(prefix) and set(names) <= AXIOMS and
                        names == sorted(set(names)), f"wrong axiom report for {q}")
                put(result, q, names)
        return result

    first = reports()
    take("REFEREE_REVISION " + revision)
    take("ALLOWED_AXIOMS Classical.choice Quot.sound propext")
    modules = sorted(doc["proof"])
    for m in modules:
        path = FORMAL / (m + ".lean")
        take(f"MODULE {m} | {path.relative_to(ROOT).as_posix()} | sha256={doc['proof'][m]}")
    counts = {}
    for m in modules:
        record, prefix = next(lines, ""), f"REFEREE_MODULE {m} "
        value = record.removeprefix(prefix)
        require(record.startswith(prefix) and value.isascii() and value.isdigit() and not value.startswith("0"),
                f"bad module count for {m}")
        counts[m] = int(value)
    take(f"PASS module axiom audit | {len(modules)} modules | {sum(counts.values())} kernel declarations")
    path = PROBLEM / "Statement.lean"
    take(f"STATEMENT {path.relative_to(ROOT).as_posix()} | sha256={digest(path)}")
    require(reports() == first, "axiom reports differ between the contracts and statement sheet")
    take(f"PASS statement contracts | {len(claims)} exact theorem types")
    require(next(lines, None) is None, "unexpected referee output")
    return counts, first


def put(table, key, value):
    require(key not in table, f"repeated field {key}")
    table[key] = value


def reach(graph, start):
    seen, pending = set(), list(start)
    while pending:
        n = pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(graph[n])
    return seen


def route(body, start, end):
    """Allow compiler-generated intermediates but require references in proof bodies."""
    todo = deque([[start]])
    visited = {start}
    while todo:
        path = todo.popleft()
        for n in sorted(body[path[-1]]):
            if n == end:
                return path + [n]
            if n not in visited:
                visited.add(n)
                todo.append(path + [n])
    raise ValueError(f"missing proof dependency from {start} to {end}")


def paths(body):
    """Follow actual proof terms across the two independent arguments."""
    contradiction = "Assembly2213.contradiction_from_local_balance"
    credit = "Assembly2213.physical_credit"
    deletion = "Assembly2213.physical_delete"
    payment = "Assembly2213.Final.localPaid"
    middle = "Assembly2213.Final.ordinary_middle"
    rank = "LocalCost.rank_bound"
    require(body[SHEET] == {THEOREM}, "the sheet must use the polymorphic theorem")
    require({REDUCTION, PAID} <= body[THEOREM], "missing final bridge")
    stages = {
        SHEET: (THEOREM,),
        THEOREM: (REDUCTION, PAID),
        REDUCTION: ("GlobalCounting.normalize", contradiction),
        contradiction: ("GlobalCounting.double_balance", credit),
        credit: ("EightPrices.globalCredit", deletion),
        deletion: ("MixedDeletion.mixed",),
        PAID: (payment, middle, rank),
        payment: ("Route.balance",),
        middle: ("SmallBridge.smallEdges", "SmallBridge.largeEdges"),
        "SmallBridge.smallEdges": ("Walks.marked_bound",),
        "SmallBridge.largeEdges": ("Walks.large_bound",),
        rank: ("FaceKernels.indexed20",),
    }
    return [route(body, start, end) for start, targets in stages.items() for end in targets]


def reports(text):
    """The report file keeps the original order and multiplicities."""
    import referee
    audit = FORMAL / "audit"
    require(text == (audit / "expected-axioms.txt").read_text(encoding="utf-8"), "changed axiom table")
    result = referee.parse_axiom_reports(text)
    require(len(result) == len(text.splitlines()) == 280 and result[THEOREM] == AXIOMS,
            "wrong axiom table size or root")
    wanted = "import FinalCover\n\n" + "".join(f"#print axioms {q}\n" for q in result)
    require((audit / "CoverReports.lean.in").read_text(encoding="utf-8") == wanted,
            "report declarations differ from printed names")
    return result


def applications(text):
    """A missing check or a compiler failure earns no negative-test credit."""
    prefix = "Cover2213Client."
    expected = [f"TYPE|{SHEET}|same=true", "TYPE|Cover2213Check.wanted|same=true"]
    expected.extend(f"TYPE|Cover2213Check.{key}|same=false" for key in NEGATIVES)
    for key in APPLICATIONS:
        if key in ("literal", "levelZero"):
            expected.append(f"TYPE|{prefix}{key}|same=true")
        expected.append(f"APPLY|{prefix}{key}")
    for name in [THEOREM, SHEET, *(prefix + k for k in APPLICATIONS), "Cover2213Check.outsideFalse"]:
        expected.append(f"AXIOMS|{name}|#[propext, Classical.choice, Quot.sound]")
    require(text == "\n".join(expected) + "\n", "incomplete or changed original-object tests")


def lines_hash(rows):
    return sha256(("\n".join(rows) + "\n").encode("utf-8")).hexdigest()


def prefix(rows, counts):
    """Parse the common prefix. Count IR-only entries separately from kernel slots."""
    require(counts == COUNTS, "unexpected module counts")
    base, owners, ir, upstream = set(), {}, {}, {}
    records = iter(rows)
    for _ in range(2535):
        tag, name = next(records).split("\t")
        require(tag == "BASE" and name and name not in base and name not in counts, "bad library module")
        base.add(name)
    original = []
    for mod, total in COUNTS.items():
        for _ in range(total):
            row = next(records)
            tag, owner, name = row.split("\t")
            require(tag == "SLOT" and owner == mod and name, f"bad declaration record in {mod}")
            put(owners, name, owner)
            if name != SHEET:
                original.append(row)
        tag, owner, count, extra = next(records).split("\t")
        require((tag, owner, count) == ("OWNER", mod, str(total)) and re.fullmatch("0|[1-9][0-9]*", extra),
                f"bad summary for {mod}")
        ir[mod] = int(extra)
    require(owners.get(SHEET) == "FinalCover" and lines_hash(sorted(original)) == ORIGINAL_SLOTS,
            "changed original declaration set or adapter")
    for row in records:
        tag, name, lib = row.split("\t")
        require(tag == "UP" and name and name not in owners and lib in base, f"bad external record {name}")
        put(upstream, name, lib)
    require(len(upstream) == 849, "wrong number of direct upstream declarations")
    outside = sorted(row for row in rows if row.startswith(("BASE\t", "UP\t")))
    require(lines_hash(outside) == LIBRARY_NAMES, "changed external names or owners")
    return owners, ir


def inventories(imported, replayed, counts, report_names):
    require(imported.endswith("\n") and replayed.endswith("\n"), "truncated inventory")
    ordinary, rebuilt = imported.splitlines(), replayed.splitlines()
    span = 2535 + sum(counts.values()) + len(counts) + 849
    require(ordinary[:span] == rebuilt[:span], "the two independent inventories disagree")
    owners, extra = prefix(ordinary[:span], counts)
    require(all(owners.get(n) == "FinalCover" for n in report_names), "unowned report")
    rows = iter(ordinary[span:])
    used, body = {}, {}
    for n in owners:
        edges = {}
        for expected in ("TYPE", "BODY", "USED"):
            label, vertex, *targets = next(rows).split("\t")
            require(label == expected and vertex == n and len(set(targets)) == len(targets)
                    and all(u in owners for u in targets), f"invalid {expected} edges of {n}")
            edges[label] = set(targets)
        body[n], used[n] = edges["BODY"], edges["USED"]
        require(edges["TYPE"] | body[n] <= used[n], f"missing term dependency at {n}")
    require(list(rows) == ["COVER_OWNERS modules=4 slots=2278 direct=849"], "ownership trailer")
    reached = reach(used, [THEOREM])
    require(Counter(owners[n] for n in reached) == REACHED and
            reached.isdisjoint({"MixedDeletion.selfControl", "Walks.control", SHEET}) and
            reach(used, [SHEET]) == reached | {SHEET}, "wrong theorem closure")
    cut = {**body, THEOREM: body[THEOREM] - {PAID}}
    broken = reach(cut, [THEOREM])
    require(PAID not in broken and REDUCTION in broken, "broken payment edge did not isolate its branch")
    tail = [
        "LIBRARY direct=849 visited=7357 axioms=#[propext, Classical.choice, Quot.sound]",
        "IMPORTED_ONLY Nat.add_comm",
    ]
    for n in ARITHMETIC:
        require(n in owners and (n in reached) == (n != "Walks.control"), f"wrong use of {n}")
        tail.append(f"ARITH {n} reached={str(n in reached).lower()}")
    tail.extend(f"REACHED {m} {REACHED[m]} of {v}" for m, v in COUNTS.items())
    last = f"COVER_REPLAY {THEOREM} owners=4 reached=2029 replayed=2278 bytes="
    require(rebuilt[span:-1] == tail and rebuilt[-1].startswith(last) and
            re.fullmatch("[1-9][0-9]*", rebuilt[-1][len(last):]), "incomplete kernel replay")
    return dict(common_sha256=lines_hash(ordinary[:span]), imported_ir=extra, paths=paths(body),
                reached=REACHED, kernel_slots=len(owners), region_bytes=int(rebuilt[-1][len(last):]))
