"""Lean audit sheets for the joint Latin proof. This module performs no I/O.

Pass the sorted, source-checked module names to generate(). Compile each
returned file separately against the same fresh objects. Require both exit
codes to be zero before passing the two UTF-8 transcripts to verify().
"""

from hashlib import sha256
import json
import re


# SHA-256 of sorted unique lines from the two independent parent transcripts,
# encoded in UTF-8 with an LF after each line. Omit their separate TOTAL rows.
# A new run must reproduce each record exactly once, including its module name.
_NAMES = "c323ac8a37761ec08b647f684cf4a14f1b1c3d368e0e2defb9448f7b9457658d"
_GRAPH = "d257707e0f5cd818af186be351c369821e6ca8f493b22e26c38754e326557d2b"
_SIZES = "b17aa2be415305144d4c02ff8cea2a2bc7b348af5ae11686c6163446efcb8d07"


def _digest(lines):
    return sha256(("\n".join(sorted(lines)) + "\n").encode("utf-8")).hexdigest()


def _names(names):
    names = list(names)
    if len(names) != 414 or names != sorted(names) or _digest(names) != _NAMES:
        raise ValueError("expected the sorted 414-module inventory")
    return names


_HEADER = """
set_option warningAsError true
set_option maxHeartbeats 0
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[@MODULES@]
  for n in [`LatinActualBoundary, `LatinEnergyBoundaries, `LatinEnergyProbe,
            `LatinEnergySigned, `Mathlib.Combinatorics.Hall.Finite] do
    if (env.getModuleIdx? n).isSome then throwError "forbidden module {n}"
"""


_CLOSURE = """  let mut repeated : NameSet := {}
  let mut project : Std.HashSet Name := {}
  let mut external : Std.HashSet Name := {}
  let mut count := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let some data := env.header.moduleData[idx]? | throwError "missing module data {mod}"
    unless data.constNames == data.constants.map (·.name) do
      throwError "mismatched name array in {mod}"
    for decl in data.constNames do
      if project.contains decl then repeated := repeated.insert decl
      project := project.insert decl
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let some data := env.header.moduleData[idx]? | throwError "missing module data {mod}"
    let ins := data.imports.map (·.module) |>.filter (fun name => modules.contains name)
    IO.println ("INPUT " ++ (toJson #[toJson mod,toJson ins]).compress)
    for info in data.constants do
      count := count + 1
      if repeated.contains info.name then
        let .thmInfo c := info | throwError "duplicate kind {info.name}"
        let some (.thmInfo d) := env.find? info.name | throwError "duplicate import"
        unless c.type == d.type && c.levelParams == d.levelParams && c.value == d.value do
          throwError "repeated theorem mismatch {info.name} at {mod}"
      match info with
      | .axiomInfo _ => throwError "local axiom at {mod}/{info.name}"
      | .quotInfo _ => throwError "local quotient primitive at {mod}/{info.name}"
      | _ => pure ()
      let mut used := #[]
      for dep in info.getUsedConstantsAsSet do
        if project.contains dep then
          used := used.push dep
        else if !external.contains dep then
          unless (env.find? dep).isSome do
            throwError "missing upstream dependency {dep} in {mod}/{info.name}"
          let axs ← collectAxioms dep
          for ax in axs do
            unless [`Classical.choice, `Quot.sound, `propext].contains ax do
              throwError "disallowed {ax} at {mod}/{info.name} through {dep}"
          external := external.insert dep
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "definition"
        | _ => "other"
      IO.println ("LOCAL " ++ (toJson #[toJson mod,toJson info.name,toJson kind,toJson (used.qsort Name.lt)]).compress)
  IO.println s!"TOTAL {count} {project.size} {external.size}"
"""


_DECLARATIONS = """  let allowed := [`Classical.choice, `Quot.sound, `propext]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing compiled module {mod}"
    let some data := env.header.moduleData[idx]? | throwError "missing kernel data for {mod}"
    for decl in data.constNames do
      unless (env.find? decl).isSome do
        throwError "missing kernel declaration {decl} in {mod}"
      let used ← collectAxioms decl
      let unexpected := used.filter (fun name => !allowed.contains name)
      unless unexpected.isEmpty do
        throwError "{mod}/{decl}: disallowed axioms {unexpected}"
    logInfo m!"REFEREE_MODULE {mod} {data.constNames.size}"
"""


def generate(names):
    """Return the two standalone Lean programs, keyed by filename."""
    names = _names(names)
    header = "import Lean\n" + "".join(f"import {n}\n" for n in names)
    header += _HEADER.replace("@MODULES@", ", ".join("`" + n for n in names))
    return {"Closure.lean": header + _CLOSURE, "Declarations.lean": header + _DECLARATIONS}


def verify(names, closure_log: str, declarations_log: str):
    """Check both complete transcripts against the independent source closures."""
    names = _names(names)
    graph = closure_log.splitlines()
    sizes = declarations_log.splitlines()
    if len(sizes) != len(names) or _digest(sizes) != _SIZES:
        raise ValueError("declaration counts differ from the parent union")
    if len(graph) != 4820 or _digest(graph[:-1]) != _GRAPH:
        raise ValueError("module imports or declaration occurrences differ from the parent union")
    totals = re.fullmatch(r"TOTAL 4405 4380 ([1-9][0-9]*)", graph[-1])
    if totals is None:
        raise ValueError("incomplete closure totals")
    seen = {}
    for line in graph[:-1]:
        if line.startswith("LOCAL "):
            mod, name, kind, deps = json.loads(line[6:])
            seen.setdefault(name, []).append((mod, kind, deps))
    repeated = {n: rows for n, rows in seen.items() if len(rows) > 1}
    if sorted(map(len, repeated.values())) != [2] * 17 + [3] * 4:
        raise ValueError("unexpected duplicate multiplicities")
    for name, rows in repeated.items():
        if any(kind != "theorem" or deps != rows[0][2] for _, kind, deps in rows):
            raise ValueError(f"conflicting declarations for {name}")
    return dict(modules=len(names), occurrences=4405, names=len(seen),
                external=int(totals[1]), repeated=sorted(repeated))
