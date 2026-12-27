module

public import Proof.FlankPins

@[expose] public section

namespace Thin.Fold.Flank
variable {r m a : Int} {T : Door r} (S : Flank r m a T)
variable {P : Dot → Prop} {k : Int}

theorem mainPin (h : T.main k=1) : S.all (k,S.z) (land (r:=r) k,S.b) :=
  .inl (.inl ⟨k,h,.inl rfl,rfl⟩)

theorem backAndForth (h : Holds S.all P) (q : T.bend k=1) :
    P (k,S.z) ↔ P (k+1,S.z) := Batch.agree h.last q

theorem through (h : Holds S.all P) (q : T.main 0=1) (g : T.next 0=1) :
    P (0,S.z) ↔ P (1,S.z) :=
  (Batch.agree h.first.first q).trans (Batch.agree h.first.last.last g).symm

theorem side_mark (h : Holds S.all P)
    (allIn : ∀ j, 0≤j → j≤r → P (j,S.z))
    (lo : 0≤k) (hi : k≤r) (e : 0<T.e k) : P (k,S.x) := by
  have := T.quota lo hi
  have := T.amount k
  have := T.limits k
  rcases (show T.main k=1 ∨ T.back k=1 ∨ T.next k=1 by omega) with b|b|b
  · exact (Batch.agree h.first.first b).mp (allIn k lo hi)
  · have := T.back_ok b
    exact (Batch.agree h.first.last.first b).mp (allIn (k-1) (by omega) (by omega))
  have := T.next_ok b
  exact (Batch.agree h.first.last.last b).mp (allIn (k+1) (by omega) (by omega))

/-- On a layer already carrying a vertical rail slot, the main label can
    be occupied only when that slot has to cross with its inner neighbour. -/
theorem reserved (h : Use S.all (k,S.b)) (on : T.bar k=1) :
    (k=0 ∧ T.u=1) ∨ (k=r-1 ∧ T.v=1) ∨ T.bend k=1 := by
  rcases use_either.mp h with h|h
  · rcases use_either.mp h with s|s
    · obtain ⟨i,g,e⟩ := Batch.uses.mp s
      have := T.main_ok g
      have d := congrArg Prod.fst e
      simp only [land] at d
      by_cases b : i=r
      · subst i; exact .inr (.inl ⟨by omega,T.mainLast g⟩)
      have y : k=i := by omega
      subst i; exact .inl (T.mainFree g (by omega) on)
    rcases use_either.mp s with t|t
    all_goals
      obtain ⟨i,_,e⟩ := Batch.uses.mp t
      exact False.elim (S.bounds.2.2.2.2.2 (congrArg Prod.snd e))
  obtain ⟨i,d,e⟩ := Batch.uses.mp h
  have t : k=i := congrArg Prod.fst e
  exact .inr (.inr (t.symm ▸ d))

end Thin.Fold.Flank
