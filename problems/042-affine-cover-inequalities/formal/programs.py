"""Build the type comparisons again from the displayed contracts and one edit per target."""
import re


def generate(claims, bindings, changed):
    """Each example also makes Lean elaborate a direct use at every universe."""
    ns = "Altered" if changed else "Original"
    lines = ["import Lean.Elab.Command", "import Paper042", "", "set_option autoImplicit false",
             "set_option maxHeartbeats 1000000", "namespace " + ns, "open Lean",
             "universe u v w", "", "def compare (source target : Name) (yes : Bool) : Elab.Term.TermElabM Unit := do",
             "  let .thmInfo c ← getConstInfo source | throwError \"expected theorem {source}\"",
             "  let .defnInfo d ← getConstInfo target | throwError \"expected type definition {target}\"",
             "  unless c.levelParams.length == d.levelParams.length do throwError \"universe count {source}\"",
             "  let t := mkConst target (c.levelParams.map Level.param)",
             "  let .ok matchesType := Kernel.isDefEq (← getEnv) {} c.type t",
             "    | throwError \"kernel error at {source}\"",
             "  unless matchesType == yes do throwError \"unexpected kernel decision at {source}\"",
             "  if yes then",
             "    unless ← Meta.withTransparency .all (Meta.isDefEq c.type t) do",
             "      throwError \"elaborator disagrees at {source}\"", ""]
    output = []
    for i, (c, b) in enumerate(zip(claims, bindings, strict=True)):
        prop = c["type"]
        original = b["original"]
        levels = b["levels"]
        target = "Shape" + str(i)
        args = ["u", "v", "w"][:levels]
        if not (c["id"] == b["id"] and len(args) == levels and
                prop.count(b["from"]) == 1 and b["from"] != b["to"] and
                len(re.findall(r"\bType\b", prop)) == levels):
            raise ValueError(f"binding mismatch at {i}")
        if changed:
            prop = prop.replace(b["from"], b["to"])
        it = iter(args)
        typed = re.sub(r"\bType\b", lambda _: "Type " + next(it), prop)
        line = ("REJECT " if changed else "MATCH ") + c["id"] + " " + original
        lines.append("def " + target + " : Prop := (\n  " + typed + "\n)")
        if not changed:
            a = ".{" + ", ".join(args) + "}" if args else ""
            lines.append(f"example : {target}{a} := @{original}{a}")
        if changed and c["id"] == "first-three":
            # This is an actual false rational value. No Real denominator conversion.
            line = "REFUTE " + c["id"] + " " + original
            lines.extend(["example : ¬ " + target + " := by",
                          "  intro h",
                          "  have lhs := h.2.2.2.2.2",
                          "  have rhs := CriticalJoin.Lines.first_three.2.2.2.2.2",
                          "  linarith only [lhs, rhs]",
                          'run_cmd IO.println "' + line + '"', ""])
            output.append(line)
            continue
        lines.extend(["run_cmd Lean.Elab.Command.liftTermElabM do",
                      "  compare " + chr(96) * 2 + original + " " + chr(96) * 2 + target
                      + (" false" if changed else " true"), '  IO.println "' + line + '"', ""])
        output.append(line)
    return ("\n".join(lines + ["end " + ns, ""]), "\n".join(output) + "\n")


def batches(claims, bindings):
    """Separate short altered-type jobs from universe-polymorphic positive checks."""
    for role, size in (("Levels", 10), ("Changed", 5)):
        for i in range(0, len(claims), size):
            key = "joint/" + role + str(1 + i // size)
            yield key, generate(claims[i:i+size], bindings[i:i+size], role == "Changed")
