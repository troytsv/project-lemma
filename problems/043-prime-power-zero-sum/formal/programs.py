"""Build the type comparisons again from the displayed contracts and the named single edits."""
import re


def generate(claims, bindings, changed):
    """Each example also makes Lean elaborate a direct use at every universe."""
    ns = "Altered" if changed else "Original"
    lines = ["import Lean", "import Paper043V2", "", "set_option autoImplicit false",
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
    tasks = []
    for c, b in zip(claims, bindings, strict=True):
        tasks.append((c, b, ""))
        if changed:
            for j, edit in enumerate(b.get("also", []), 2):
                if set(edit) != {"from", "to"}:
                    raise ValueError("invalid mutation fields")
                tasks.append((c, {**b, **edit}, f".{j}"))
    seen = set()
    for i, (c, b, suffix) in enumerate(tasks):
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
            prop = "\n".join(line.rstrip() for line in prop.replace(b["from"], b["to"]).splitlines())
        key = (original, " ".join(prop.split()))
        if key in seen:
            raise ValueError("duplicate comparison")
        seen.add(key)
        it = iter(args)
        typed = re.sub(r"\bType\b", lambda _: "Type " + next(it), prop)
        # This original was declared with Lean section variables. Its Fintype
        # instance comes after the group instances. Test that signature exactly
        # as well as its direct application in the printed binder order.
        if original == "TwoTests.split_avoiding":
            start = ("∀ {J : Type u} [Fintype J] {H : Type v} {L : Type w}\n"
                     "    [AddCommGroup H] [AddCommGroup L]")
            direct = ("∀ {J : Type u} {H : Type v} {L : Type w}\n"
                      "    [AddCommGroup H] [AddCommGroup L] [Fintype J]")
            if not typed.startswith(start):
                raise ValueError("unexpected split binder order")
            if not changed:
                lines.extend(["example : (\n  " + typed + "\n) := by",
                              "  intro J finite H L groupH groupL",
                              "  exact @TwoTests.split_avoiding.{u, v, w} J H L groupH groupL finite", ""])
            typed = direct + typed[len(start):]
        line = ("REJECT " if changed else "MATCH ") + c["id"] + suffix + " " + original
        lines.append("def " + target + " : Prop := (\n  " + typed + "\n)")
        if not changed:
            a = ".{" + ", ".join(args) + "}" if args else ""
            lines.append(f"example : {target}{a} := @{original}{a}")
        lines.extend(["run_cmd Lean.Elab.Command.liftTermElabM do",
                      "  compare " + chr(96) * 2 + original + " " + chr(96) * 2 + target
                      + (" false" if changed else " true"), '  IO.println "' + line + '"', ""])
        output.append(line)
    return ("\n".join(lines + ["end " + ns, ""]), "\n".join(output) + "\n")
