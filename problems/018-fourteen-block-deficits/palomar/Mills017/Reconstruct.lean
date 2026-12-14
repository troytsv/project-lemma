module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Mills017

/-- The four parallel classes of the affine plane of order three. -/
def oaWord (i j : Fin 3) : Fin 4 → Fin 3 :=
  fun c => if c = 0 then i else if c = 1 then j else if c = 2 then i+j else j-i

/-- The nine transversals of its four parallel classes. -/
def splitPlaneWords : Finset (Fin 4 → Fin 3) :=
  Finset.univ.image (fun ij : Fin 3 × Fin 3 => oaWord ij.1 ij.2)

private theorem agree_eq {W : Finset (Fin 4 → Fin 3)}
    (hone : ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      (Finset.univ.filter (fun c : Fin 4 => a c = b c)).card = 1)
    {a b : Fin 4 → Fin 3} (ha : a ∈ W) (hb : b ∈ W)
    {c d : Fin 4} (hcd : c ≠ d) (hc : a c = b c) (hd : a d = b d) : a = b := by
  by_contra hab
  have hsub : {c,d} ⊆ Finset.univ.filter (fun k => a k = b k) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [hc]
    · simp [hd]
  have hcard := Finset.card_le_card hsub
  rw [hone a ha b hb hab] at hcard
  simp [hcd] at hcard


private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega

private theorem reduced_square (A : Fin 3 → Fin 3 → Fin 3)
    (hr : ∀ i, Function.Injective (A i))
    (hc : ∀ j, Function.Injective (fun i => A i j))
    (hrow : ∀ j, A 0 j = j) (hcol : ∀ i, A i 0 = i) :
    ∀ i j, A i j = i+j := by
  have p11a : A 1 1 ≠ 1 := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 0) (hr 1 (h.trans (hcol 1).symm))
  have p12a : A 1 2 ≠ 1 := by
    intro h
    exact (by decide : (2 : Fin 3) ≠ 0) (hr 1 (h.trans (hcol 1).symm))
  have p12b : A 1 2 ≠ 2 := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 0) (hc 2 (h.trans (hrow 2).symm))
  have p12 : A 1 2 = 0 := by omega
  have p11b : A 1 1 ≠ 0 := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 2) (hr 1 (h.trans p12.symm))
  have p11 : A 1 1 = 2 := by omega
  have p21a : A 2 1 ≠ 1 := by
    intro h
    exact (by decide : (2 : Fin 3) ≠ 0) (hc 1 (h.trans (hrow 1).symm))
  have p21b : A 2 1 ≠ 2 := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 0) (hr 2 (h.trans (hcol 2).symm))
  have p21 : A 2 1 = 0 := by omega
  have p22a : A 2 2 ≠ 0 := by
    intro h
    exact (by decide : (2 : Fin 3) ≠ 1) (hc 2 (h.trans p12.symm))
  have p22b : A 2 2 ≠ 2 := by
    intro h
    exact (by decide : (2 : Fin 3) ≠ 0) (hr 2 (h.trans (hcol 2).symm))
  have p22 : A 2 2 = 1 := by omega
  intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    first | exact hrow _ | exact hcol _ | exact p11 | exact p12 | exact p21 | exact p22

private theorem orthogonal_mate (B : Fin 3 → Fin 3 → Fin 3)
    (hr : ∀ i, Function.Injective (B i))
    (hc : ∀ j, Function.Injective (fun i => B i j)) (hrow : ∀ j, B 0 j = j)
    (ho : Function.Injective (fun ij : Fin 3 × Fin 3 => (ij.1+ij.2, B ij.1 ij.2))) :
    ∀ i j, B i j = j-i := by
  have hdiag {i j : Fin 3} (hi : i ≠ 0) : B i j ≠ j := by
    intro h
    exact hi (hc j (h.trans (hrow j).symm))
  have hfirst {i : Fin 3} (hi : i ≠ 0) : B i 0 ≠ i := by
    intro h
    have hh : (i, (0 : Fin 3)) = (0, i) := ho (by
      change (i+0, B i 0) = (0+i, B 0 i)
      simp [h,hrow])
    exact hi (congrArg Prod.fst hh)
  have p10 : B 1 0 = 2 := by
    have := hdiag (j := 0) (by decide : (1 : Fin 3) ≠ 0)
    have := hfirst (by decide : (1 : Fin 3) ≠ 0)
    omega
  have p20 : B 2 0 = 1 := by
    have := hdiag (j := 0) (by decide : (2 : Fin 3) ≠ 0)
    have := hfirst (by decide : (2 : Fin 3) ≠ 0)
    omega
  have p11 : B 1 1 = 0 := by
    have := hdiag (j := 1) (by decide : (1 : Fin 3) ≠ 0)
    have hn : B 1 1 ≠ 2 := fun h =>
      (by decide : (1 : Fin 3) ≠ 0) (hr 1 (h.trans p10.symm))
    omega
  have p12 : B 1 2 = 1 := by
    have := hdiag (j := 2) (by decide : (1 : Fin 3) ≠ 0)
    have hn : B 1 2 ≠ 0 := fun h =>
      (by decide : (2 : Fin 3) ≠ 1) (hr 1 (h.trans p11.symm))
    omega
  have p22 : B 2 2 = 0 := by
    have := hdiag (j := 2) (by decide : (2 : Fin 3) ≠ 0)
    have hn : B 2 2 ≠ 1 := fun h =>
      (by decide : (2 : Fin 3) ≠ 0) (hr 2 (h.trans p20.symm))
    omega
  have p21 : B 2 1 = 2 := by
    have := hdiag (j := 1) (by decide : (2 : Fin 3) ≠ 0)
    have hn : B 2 1 ≠ 0 := fun h =>
      (by decide : (1 : Fin 3) ≠ 2) (hr 2 (h.trans p22.symm))
    omega
  intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    first | exact hrow _ | exact p10 | exact p20 | exact p11 | exact p12 | exact p21 | exact p22


/-- An extremal nine-word family is the split affine plane after relabeling each group. -/
theorem reconstructSplitPlane (W : Finset (Fin 4 → Fin 3)) (hcard : W.card = 9)
    (hone : ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      (Finset.univ.filter (fun c : Fin 4 => a c = b c)).card = 1) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 3),
      W.image (fun w c => σ c (w c)) = splitPlaneWords := by
  let p (w : W) : Fin 3 × Fin 3 := (w.val 0,w.val 1)
  have hp : Function.Injective p := by
    intro a b h
    apply Subtype.ext
    exact agree_eq hone a.property b.property (by decide)
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  let e : W ≃ Fin 3 × Fin 3 := Equiv.ofBijective p
    ((Fintype.bijective_iff_injective_and_card p).2 ⟨hp, by simp [hcard]⟩)
  let w (i j : Fin 3) : Fin 4 → Fin 3 := (e.symm (i,j)).val
  have hx (i j : Fin 3) : w i j 0 = i :=
    congrArg Prod.fst (e.apply_symm_apply (i,j))
  have hy (i j : Fin 3) : w i j 1 = j :=
    congrArg Prod.snd (e.apply_symm_apply (i,j))
  have hw {i j k l : Fin 3} {c d : Fin 4} (cd : c ≠ d)
      (hc : w i j c = w k l c) (hd : w i j d = w k l d) : (i,j) = (k,l) := by
    apply e.symm.injective
    exact Subtype.ext (agree_eq hone (e.symm (i,j)).property (e.symm (k,l)).property cd hc hd)
  have hr {c : Fin 4} (h : (0 : Fin 4) ≠ c) (i : Fin 3) :
      Function.Injective (fun j => w i j c) := by
    intro j l h'
    exact congrArg Prod.snd (hw h ((hx i j).trans (hx i l).symm) h')
  have hc {c : Fin 4} (h : (1 : Fin 4) ≠ c) (j : Fin 3) :
      Function.Injective (fun i => w i j c) := by
    intro i k h'
    exact congrArg Prod.fst (hw h ((hy i j).trans (hy k j).symm) h')
  let eA : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective (fun j => w 0 j 2) ⟨hr (by decide) 0,
      Finite.surjective_of_injective (hr (by decide) 0)⟩
  let eB : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective (fun j => w 0 j 3) ⟨hr (by decide) 0,
      Finite.surjective_of_injective (hr (by decide) 0)⟩
  let x (i : Fin 3) := eA.symm (w i 0 2)
  have hxi : Function.Injective x := fun _ _ h => hc (by decide) 0 (eA.symm.injective h)
  let eX : Equiv.Perm (Fin 3) := Equiv.ofBijective x ⟨hxi,Finite.surjective_of_injective hxi⟩
  have heX0 : eX 0 = 0 := eA.symm_apply_apply 0
  have heXsymm0 : eX.symm 0 = 0 :=
    eX.injective ((eX.apply_symm_apply 0).trans heX0.symm)
  let A (i j : Fin 3) := eA.symm (w (eX.symm i) j 2)
  let B (i j : Fin 3) := eB.symm (w (eX.symm i) j 3)
  have har (i : Fin 3) : Function.Injective (A i) :=
    fun _ _ h => hr (by decide) (eX.symm i) (eA.symm.injective h)
  have hbr (i : Fin 3) : Function.Injective (B i) :=
    fun _ _ h => hr (by decide) (eX.symm i) (eB.symm.injective h)
  have hac (j : Fin 3) : Function.Injective (fun i => A i j) :=
    fun _ _ h => eX.symm.injective (hc (by decide) j (eA.symm.injective h))
  have hbc (j : Fin 3) : Function.Injective (fun i => B i j) :=
    fun _ _ h => eX.symm.injective (hc (by decide) j (eB.symm.injective h))
  have ha0 (j : Fin 3) : A 0 j = j := by
    unfold A
    rw [heXsymm0]
    exact eA.symm_apply_apply j
  have hb0 (j : Fin 3) : B 0 j = j := by
    unfold B
    rw [heXsymm0]
    exact eB.symm_apply_apply j
  have hca (i : Fin 3) : A i 0 = i := eX.apply_symm_apply i
  have hA := reduced_square A har hac ha0 hca
  have ho : Function.Injective (fun ij : Fin 3 × Fin 3 => (ij.1+ij.2, B ij.1 ij.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have h2 : A i j = A k l := (hA i j).trans ((congrArg Prod.fst h).trans (hA k l).symm)
    have h3 : B i j = B k l := congrArg Prod.snd h
    have eq := hw (by decide : (2 : Fin 4) ≠ 3) (eA.symm.injective h2) (eB.symm.injective h3)
    have eh : j = l := congrArg Prod.snd eq
    exact Prod.ext (eX.symm.injective (congrArg Prod.fst eq)) eh
  have hB := orthogonal_mate B hbr hbc hb0 ho
  let σ (c : Fin 4) : Equiv.Perm (Fin 3) :=
    if c = 0 then eX else if c = 1 then Equiv.refl _ else if c = 2 then eA.symm else eB.symm
  have hword (i j : Fin 3) : (fun c => σ c (w (eX.symm i) j c)) = oaWord i j := by
    funext c
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp [σ, oaWord, hx]
    · simp [σ, oaWord, hy]
    · simpa [σ, oaWord, A] using hA i j
    · simpa [σ, oaWord, B] using hB i j
  refine ⟨σ, Finset.ext ?_⟩
  intro z
  simp only [Finset.mem_image, splitPlaneWords, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨⟨i,j⟩, hij⟩ := e.symm.surjective ⟨u,hu⟩
    have hu' : w i j = u := congrArg Subtype.val hij
    refine ⟨(eX i,j), ?_⟩
    simpa [hu'] using (hword (eX i) j).symm
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact ⟨w (eX.symm i) j, (e.symm (eX.symm i,j)).property, hword i j⟩

end Mills017
