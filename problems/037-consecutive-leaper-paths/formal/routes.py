"""Read reachability in the local part of the actual kernel environment."""
from hashlib import sha256
import json
import re
from lean_tools import FORMAL, require, run


def reachable(graph, root):
    seen, todo = set(), [root]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        require(name in graph, f"incomplete closure at {name}")
        seen.add(name)
        todo.extend(graph[name])
    return seen


def trace(printed, names, show):
    # Before the traversal Lean reads the compiled types and definitions.
    # Keep the full text for human inspection. The reports are delimited
    # independently of the pretty printer's line wrapping.
    lead, sep, body = printed.partition("\nEDGE\t")
    require(sep and not re.search(r"^(?:ROOT |UNION |.*(?:error|warning): )", lead, re.M),
            "incomplete type or definition readback")
    for name in names:
        require(len(re.findall(r"^@?" + re.escape(name) + r"(?=\s|$)", lead, re.M)) == 1,
                f"theorem readback {name}")
    for name in show:
        require(len(re.findall(r"^(?:@\[[^\n]*?\] )?(?:def|theorem|abbrev) " + re.escape(name) +
                               r"(?:\.\{[\w, ]+\})?(?=\s|$)", lead, re.M)) == 1, f"definition readback {name}")
    graph, counts = {}, {}
    rows = ("EDGE\t" + body).splitlines()
    for row in rows[:-1]:
        if row.startswith("EDGE\t"):
            prefix, name, *children = row.split("\t")
            require(name and name not in graph and children, f"bad or duplicate edge line {name}")
            if children == [""]:
                children = []
            require(all(children) and len(set(children)) == len(children), f"duplicate child of {name}")
            graph[name] = sorted(children)
        elif row.startswith("ROOT "):
            _, name, number = row.split()
            require(number.isdecimal() and name not in counts, f"duplicate root or size {name}")
            counts[name] = int(number)
        else:
            raise ValueError(f"unexpected route diagnostic {row}")
    require(rows[-1] == f"UNION {len(graph)}" and list(counts) == list(names), "wrong union or root order")
    visited = set()
    for root in names:
        closure = reachable(graph, root)
        require(len(closure) == counts[root], f"wrong closure size for {root}")
        visited.update(closure)
    require(visited == graph.keys(), "unreachable extra nodes")
    return graph, counts


def graph_hash(graph):
    return sha256(json.dumps(graph, sort_keys=True, separators=(",", ":"),
                             ensure_ascii=False).encode("utf-8")).hexdigest()


def check(printed, names, spec):
    graph, counts = trace(printed, names, spec["read"])
    require(counts == spec["counts"] and len(graph) == spec["union"], "changed counts")
    for path in spec["direct"]:
        require(len(path) >= 2 and path[0] in names, "not a theorem path")
        for x,y in zip(path, path[1:]):
            require(y in graph.get(x, []), f"missing direct edge {x} -> {y}")
    for name, excluded in spec["avoid"].items():
        require(name in names and excluded and all(x in graph for x in excluded), "unknown exclusion")
        require(not reachable(graph, name).intersection(excluded), f"unexpected dependency of {name}")
    require(graph_hash(graph) == spec["graph_sha256"], "compiled local graph differs")
    return len(graph)


def replay(cmd, env, out, names, spec):
    with (out / "Query.lean").open("xb") as file:
        file.write((FORMAL / "Query.lean.in").read_bytes())
    report = run([*cmd, "Query.lean"], out, env, out / "query.log")
    count = check(report, names, spec)
    print(f"PASS {len(names)} theorem closures, {count} reachable local declarations, "
          f"{len(spec['direct'])} explicit routes", flush=True)
    return report
