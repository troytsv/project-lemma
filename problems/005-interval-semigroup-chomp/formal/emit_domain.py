"""Generate a kernel-checked table of legal suffix columns for one interval semigroup."""
from argparse import ArgumentParser
from functools import cache
from pathlib import Path
from emit_columns import generate


def emit(a, k, g, output):
    width = g + 1
    generate(a, k, g, range(width+1), output)
    body = output.read_text(encoding="utf8").replace("import IdealColumns","import IdealColumns\nimport FiniteVerdict")
    body, end = body.rsplit("\nend ",1)
    rows = [body]
    def generated(d):
        return d >= 0 and d % a <= d//a*k
    gaps = [i for i in range(1,width) if not generated(i)]
    masks = [sum(1 << i for i in gaps if generated(x+i)) for x in range(width+1)]
    preds = {v: sum(1<<i for i in gaps if generated(v-i)) for v in gaps}

    @cache
    def table(u):
        if not u:
            return 1, (0,)*width
        v = u.bit_length()-1
        forced = u & preds[v]
        n,low = table(u ^ (1<<v))
        m,high = table(u & ~forced)
        return n+m, tuple(l | (((1<<m)-1 if forced>>i&1 else h)<<n)
                          for i,(l,h) in enumerate(zip(low,high)))

    rows += ["set_option maxHeartbeats 16000000", "set_option maxRecDepth 20000"]
    for u in sorted(set(masks)):
        n,cols = table(u)
        literals = ",".join(hex(i) for i in cols)
        rows += [f"private def t{u} : Pack {width} := ⟨{n},fun i => (#[{literals}] : Array Nat)[i.val]!⟩",
                 f"private theorem vt{u} : Covers rel {u} t{u} := by",
                 f"  have ns : pack{u}.size = t{u}.size := by decide +kernel",
                 f"  have cs : ∀ i, pack{u}.col i = t{u}.col i := by decide +kernel",
                 f"  intro p hp; obtain ⟨j,hj,hc⟩ := covers{u} p hp",
                 "  exact ⟨j,ns ▸ hj,fun i => by rw [← cs]; exact hc i⟩"]
    rows += [f"private def carrier (x : Nat) : Nat := if x < {width} then",
             "  (#["+",".join(map(str,masks[:-1]))+"] : Array Nat)[x]! else "+str(masks[-1]),
             f"private def getPack (u : Nat) : Pack {width} := match u with"]
    for u in sorted(set(masks)):
        rows += [f"  | {u} => t{u}"]
    rows += [f"  | _ => emptyPack {width}", "private def chosen (x : Nat) := getPack (carrier x)",
             "def domainAt (x : Nat) : Nat × (Nat → Nat) := (2^(chosen x).size-1,lookup (chosen x))",
             f"private theorem genAll : ∀ d, {width} ≤ d → Generated {a} {k} d := by",
             f"  apply conductor_of_block (a := {a}) (g := {g}) (by decide)",
             f"  intro d hlo hhi; rw [generated_iff_mod_le (by decide : 0 < {a})]",
             "  interval_cases d <;> decide",
             f"private theorem earlyBits : ∀ x i : Fin {width}, (carrier x).testBit i = (gap {a} {k} i && av {a} {k} (x.val+i)) := by decide +kernel",
             f"private theorem fullBits : ∀ i : Fin {width}, ({masks[-1]} : Nat).testBit i = gap {a} {k} i := by decide +kernel",
             f"private theorem agreement (x : Nat) (i : Fin {width}) : (carrier x).testBit i = (gap {a} {k} i && av {a} {k} (x+i)) := by",
             f"  by_cases h : x < {width}", "  · exact earlyBits ⟨x,h⟩ i",
             f"  · have hav : av {a} {k} (x+i) = true := (av_spec (by decide)).mpr ⟨by omega,genAll _ (by omega)⟩",
             "    simp only [carrier,ite_eq_right h,hav,Bool.and_true]; exact fullBits i",
             f"private theorem earlyCover : ∀ x : Fin {width}, Covers rel (carrier x) (chosen x) := by",
             "  intro x; fin_cases x"]
    rows.extend(f"  · exact vt{u}" for u in masks[:-1])
    rows += ["private theorem covered (x : Nat) : Covers rel (carrier x) (chosen x) := by",
             f"  by_cases h : x < {width}", "  · exact earlyCover ⟨x,h⟩",
             "  · simp only [chosen,carrier,ite_eq_right h]", f"    exact vt{masks[-1]}",
             f"theorem coverage (x : Nat) {{C : Set Nat}} (hc : LegalSuffix {a} {k} x C) :",
             "    ∃ j, (domainAt x).1.testBit j = true ∧ ∀ d, ((domainAt x).2 d).testBit j = assignment C d :=",
             "  Columns.physical (by decide) genAll (agreement x) (covered x) hc",
             "#print axioms coverage", "\nend "+end]
    output.write_text("\n".join(rows),encoding="utf8")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for name in ("a","k","g"):
        p.add_argument(name,type=int)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    emit(args.a,args.k,args.g,args.output)
