module

public import Proof.Strand
public import Proof.ThreadIn

@[expose] public section

namespace Thin.Cord
open Fold

variable {r a : Int} {M E N K : Zone} {x y z w : Place} {F G : Wire} {p q : Dot}

namespace Strand

theorem reverse (d : Strand r a M E x y F) : Strand r a M E y x F := by
  obtain ⟨T,h,g⟩ := d
  obtain ⟨A,l,t,mem,step⟩ := T.backwards
  exact ⟨A,⟨l.trans h.dst,t.trans h.src,fun p => (mem _).trans (h.marks p),
    fun q u => h.keys ((mem _).1 u),fun i j k => h.valid ((step _ _).1 k)⟩,
    fun p q u => (step _ _).2 (g u)⟩

/-- Replace one designated mark-to-key edge. Other designated incidences
    survive even if they meet the replaced edge. -/
theorem graft (d : Strand r a M E x y F) (e : Strand r a N K z w)
    (f : F p q) (g : ∀ u v, G u v → F u v ∧ (u≠p ∨ v≠q))
    (m : Split M N) (k : Split E K)
    (j : Step (Leg r a) (.inl p) z) (h : Step (Leg r a) w (.inr q)) :
    Strand r a (cup M N) (cup E K) x y G := by
  obtain ⟨T,t,lock⟩ := d
  obtain ⟨U,b,_⟩ := e
  obtain ⟨C,src,dst,mem,edge⟩ := Trace.insert (t.disjoint b m k) (lock f)
  refine ⟨C,⟨src.trans t.src,dst.trans t.dst,?_,?_,?_⟩,?_⟩
  · intro i; rw [mem,t.marks,b.marks]; rfl
  · intro q a; exact ((mem _).1 a).imp (fun v => t.keys v) (fun v => b.keys v)
  · intro u v a
    rcases (edge _ _).1 a with c|c|c|c
    · exact t.valid c.1
    · exact b.valid c
    · rw [b.src] at c
      exact follows j c
    rw [b.dst] at c
    exact follows h c
  intro u v a
  obtain ⟨l,o⟩ := g u v a
  refine (edge _ _).2 (.inl ⟨lock l,?_⟩)
  simp only [Ends,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,and_self,or_false]
  exact fun e => o.elim (fun h => h e.1) (fun h => h e.2)

end Strand
end Thin.Cord
