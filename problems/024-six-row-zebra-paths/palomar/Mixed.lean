module

public import Path

@[expose] public section


namespace Zebra
open Finset
variable {V : Type*} {adj : V → V → Prop} {m : ℕ} {f : Fin m → V}

/-- Leave out position 2k. The remaining consecutive pairs exhaust the cover. -/
theorem pair_cover (p : IsPath adj f) (T : Finset V)
    (hit : ∀ x y, adj x y → x ∈ T ∨ y ∈ T)
    (long : 2*T.card < m) (k : ℕ) :
    ∀ x ∈ T, ∃ i : Fin m, i.val ≤ 2*T.card ∧ i.val ≠ 2*k ∧ f i = x := by
  classical
  let left (j : Fin T.card) := if j.val < k then 2*j.val else 2*j.val+1
  have selectOne (j : Fin T.card) :
      ∃ i : Fin m, left j ≤ i.val ∧ i.val ≤ left j + 1 ∧ f i ∈ T := by
    have bound : left j + 1 < m := by unfold left; split <;> omega
    let a : Fin m := ⟨left j,by omega⟩
    let b : Fin m := ⟨left j+1,bound⟩
    rcases hit _ _ (p.2 a b rfl) with ha | hb
    · exact ⟨a,le_rfl,Nat.le_succ _,ha⟩
    · exact ⟨b,Nat.le_succ _,le_rfl,hb⟩
  choose idx low high marked using selectOne
  let pick (j : Fin T.card) : T := ⟨f (idx j),marked j⟩
  have inj : Function.Injective pick := by
    intro i j e
    have q : idx i = idx j := p.1 (congrArg Subtype.val e)
    have a := low i
    have b := high i
    have c := low j
    have d := high j
    apply Fin.ext
    unfold left at a b c d
    split_ifs at a b c d <;> omega
  have onto := ((Fintype.bijective_iff_injective_and_card pick).mpr ⟨inj,by simp⟩).2
  intro x hx
  obtain ⟨j,hj⟩ := onto ⟨x,hx⟩
  have u := low j
  have v := high j
  refine ⟨idx j,?_,?_,congrArg Subtype.val hj⟩ <;>
    unfold left at u v <;> split_ifs at u v <;> omega

/-- A two-colored graph with a vertex cover meeting both colors loses one
    from the usual bound of twice the cover size plus one. -/
theorem mixed_cover (p : IsPath adj f) (T : Finset V)
    (hit : ∀ x y, adj x y → x ∈ T ∨ y ∈ T)
    (color : V → ℕ) (flip : ∀ x y, adj x y → color x + color y = 1)
    (mixed : ∃ x ∈ T, ∃ y ∈ T, color x ≠ color y) : m ≤ 2*T.card := by
  by_contra! long
  let z : Fin m := ⟨0,by omega⟩
  have parity (i : ℕ) (hi : i < m) :
      if i%2 = 0 then color (f ⟨i,hi⟩) = color (f z)
      else color (f ⟨i,hi⟩) + color (f z) = 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have prev : i < m := by omega
      have step := flip _ _ (p.2 ⟨i,prev⟩ ⟨i+1,hi⟩ rfl)
      specialize ih prev
      split_ifs at ih ⊢ <;> omega
  have common (x : V) (hx : x ∈ T) : color x + color (f z) = 1 := by
    obtain ⟨i,_,_,rfl⟩ := pair_cover p T hit long 0 x hx
    have odd : i.val % 2 ≠ 0 := by
      intro even
      obtain ⟨j,_,skip,eq⟩ := pair_cover p T hit long (i.val/2) (f i) hx
      have same := p.1 eq
      omega
    simpa [odd] using parity i.val i.isLt
  obtain ⟨x,hx,y,hy,neq⟩ := mixed
  have a := common x hx
  have b := common y hy
  omega

#print axioms pair_cover
#print axioms mixed_cover
end Zebra
