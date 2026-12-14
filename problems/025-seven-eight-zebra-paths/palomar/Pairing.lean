module

public import Every

@[expose] public section

namespace SixCenter
open Zebra Finset
variable {V : Type*} {adj : V → V → Prop} {m : ℕ} {f : Fin m → V}

/-- If the length equals twice the cover size, a pair in positions 2i and
2i+1 has exactly one mark. Once a mark occurs first it always occurs first. -/
theorem switch (p : IsPath adj f) (T : Finset V)
    (hit : ∀ x y, adj x y → x ∈ T ∨ y ∈ T)
    (len : m = 2*T.card) {i j : Fin m}
    (even : i.val%2 = 0) (odd : j.val%2 = 1) (lt : i.val < j.val)
    (hi : f i ∈ T) (hj : f j ∈ T) : False := by
  have selectOne (k : Fin T.card) : ∃ a : Fin m, a.val/2 = k.val ∧ f a ∈ T := by
    let a : Fin m := ⟨2*k.val,by omega⟩
    let b : Fin m := ⟨2*k.val+1,by omega⟩
    rcases hit _ _ (p.2 a b rfl) with ha|hb
    · exact ⟨a,by simp [a],ha⟩
    · exact ⟨b,by simp only [b]; omega,hb⟩
  choose pos rank good using selectOne
  let chooseMark (k : Fin T.card) : T := ⟨f (pos k),good k⟩
  have inj : Function.Injective chooseMark := by
    intro a b h
    have e := p.1 (show f (pos a) = f (pos b) from congrArg Subtype.val h)
    exact Fin.ext ((rank a).symm.trans ((congrArg (fun i : Fin m => i.val/2) e).trans (rank b)))
  have onto := ((Fintype.bijective_iff_injective_and_card chooseMark).mpr ⟨inj,by simp⟩).2
  have unique (a b : Fin m) (ha : f a ∈ T) (hb : f b ∈ T) (same : a.val/2=b.val/2) : a=b := by
    obtain ⟨u,hu⟩ := onto ⟨f a,ha⟩
    obtain ⟨v,hv⟩ := onto ⟨f b,hb⟩
    have ea : pos u = a := p.1 (congrArg Subtype.val hu)
    have eb : pos v = b := p.1 (congrArg Subtype.val hv)
    subst a; subst b
    exact congrArg pos (Fin.ext ((rank u).symm.trans (same.trans (rank v))))
  have later (k : ℕ) (hk : k < m) (eq : k%2=0) (le : i.val ≤ k) : f ⟨k,hk⟩ ∈ T := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases e : k=i.val
      · subst k; exact hi
      let b : Fin m := ⟨k-1,by omega⟩
      rcases hit _ _ (p.2 b ⟨k,hk⟩ (by simp only [b]; omega)) with h|h
      · have old := ih (k-2) (by omega) (by omega) (by omega) (by omega)
        have u := unique _ _ old h (by simp only [b]; omega)
        have := congrArg Fin.val u
        simp only [b] at this
        omega
      · exact h
  have a := later (j.val-1) (by omega) (by omega) (by omega)
  have e := unique _ _ a hj (by simp only; omega)
  have := congrArg Fin.val e
  simp only at this
  omega

/-- A balanced cover and a path of twice its size fix the complete pattern of
covered positions, independently of the particular optimal path. -/
theorem pattern [DecidableEq V] (p : IsPath adj f) (T : Finset V)
    (hit : ∀ x y, adj x y → x ∈ T ∨ y ∈ T) (len : m = 2*T.card)
    (col : V → ℕ) (flip : ∀ x y, adj x y → col x + col y = 1)
    (exchange : V → V) (inj : Function.Injective exchange)
    (bal : ∀ x ∈ T, exchange x ∈ T ∧ col (exchange x) ≠ col x)
    (i : Fin m) : f i ∈ T ↔
      (i.val < T.card ∧ i.val%2=1) ∨ (T.card ≤ i.val ∧ i.val%2=0) := by
  let z : Fin m := ⟨0,by have := i.isLt; omega⟩
  have color (k : ℕ) (hk : k < m) :
      if k%2 = 0 then col (f ⟨k,hk⟩) = col (f z)
      else col (f ⟨k,hk⟩) + col (f z) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have less : k < m := by omega
      have step := flip _ _ (p.2 ⟨k,less⟩ ⟨k+1,hk⟩ rfl)
      specialize ih less
      split_ifs at ih ⊢ <;> omega
  have half {k : ℕ} (pick : Fin k → Fin m) (one : Function.Injective pick)
      (good : ∀ j, f (pick j) ∈ T) (par : ∀ j l, (pick j).val%2 = (pick l).val%2) : 2*k ≤ T.card := by
    let U := univ.image (f ∘ pick)
    have sub : U ⊆ T := by
      intro x h; obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact good j
    have mono (x) (hx : x ∈ U) (y) (hy : y ∈ U) : col x = col y := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      obtain ⟨l,_,rfl⟩ := mem_image.mp hy
      have a : if (pick j).val%2=0 then col (f (pick j))=col (f z) else col (f (pick j))+col (f z)=1 := color _ (pick j).isLt
      have b : if (pick l).val%2=0 then col (f (pick l))=col (f z) else col (f (pick l))+col (f z)=1 := color _ (pick l).isLt
      change col (f (pick j)) = col (f (pick l))
      have := par j l
      split_ifs at a b <;> omega
    have apart : Disjoint U (U.image exchange) := by
      apply disjoint_left.mpr
      intro x hx hy; obtain ⟨y,h,rfl⟩ := mem_image.mp hy
      exact (bal _ (sub h)).2 (mono _ hx _ h)
    have all : U ∪ U.image exchange ⊆ T := by
      apply union_subset sub
      intro x hx; obtain ⟨y,h,rfl⟩ := mem_image.mp hx; exact (bal _ (sub h)).1
    have count := card_le_card all
    rw [card_union_of_disjoint apart,card_image_of_injective _ inj] at count
    have size : U.card = k := by
      unfold U
      rw [card_image_of_injective _ (p.1.comp one),card_univ,Fintype.card_fin]
    omega
  have place (a : Fin m) (ha : f a ∈ T) :
      (a.val < T.card ∧ a.val%2=1) ∨ (T.card ≤ a.val ∧ a.val%2=0) := by
    by_cases even : a.val%2=0
    · right; refine ⟨?_,even⟩
      let pick (j : Fin (T.card-a.val/2)) : Fin m := ⟨a.val+2*j.val,by omega⟩
      have h : ∀ j, f (pick j) ∈ T := by
        intro j
        let b : Fin m := ⟨(pick j).val+1,by simp only [pick]; omega⟩
        rcases hit _ _ (p.2 (pick j) b rfl) with good|bad
        · exact good
        · exact False.elim (switch p T hit len even (by simp only [b,pick]; omega)
            (by simp only [b,pick]; omega) ha bad)
      have size := half pick (by intro x y e; have := congrArg Fin.val e; simp only [pick] at this; exact Fin.ext (by omega))
        h (by intro x y; simp only [pick]; omega)
      omega
    · left; refine ⟨?_,by omega⟩
      let pick (j : Fin (a.val/2+1)) : Fin m := ⟨2*j.val+1,by omega⟩
      have h : ∀ j, f (pick j) ∈ T := by
        intro j
        let b : Fin m := ⟨2*j.val,by omega⟩
        rcases hit _ _ (p.2 b (pick j) rfl) with bad|good
        · exact False.elim (switch p T hit len (by simp only [b]; omega) (by omega)
            (by simp only [b]; omega) bad ha)
        · exact good
      have size := half pick (by intro x y e; have := congrArg Fin.val e; simp only [pick] at this; exact Fin.ext (by omega))
        h (by intro x y; simp only [pick]; omega)
      omega
  refine ⟨place i,?_⟩
  rintro (⟨h,e⟩|⟨h,e⟩)
  · let a : Fin m := ⟨i.val-1,by omega⟩
    rcases hit _ _ (p.2 a i (by simp only [a]; omega)) with bad|good
    · have := place a bad; simp only [a] at this; omega
    · exact good
  · let a : Fin m := ⟨i.val+1,by omega⟩
    rcases hit _ _ (p.2 i a rfl) with good|bad
    · exact good
    · have := place a bad; simp only [a] at this; omega
#print axioms switch
#print axioms pattern
end SixCenter
