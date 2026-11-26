import AnchorLayoutData

namespace CoverForty.DoubledAnchor
open Finset

private def qualifies (f : Mask → ℕ) (j : Fin 25) : Prop :=
  if firstMask j = secondMask j then 2 ≤ f (firstMask j)
  else 1 ≤ f (firstMask j) ∧ (secondMask j = 0 ∨ 1 ≤ f (secondMask j))

private def extra (f : Mask → ℕ) :=
  f 3 + f 5 + f 6 + 2*f 7 + f 9 + f 10 + 2*f 11 + f 12 + 2*f 13 + 2*f 14 + 3*f 15

private theorem budget {f : Mask → ℕ} (hf : margins f) : extra f = 2 := by
  obtain ⟨_,total,c₀,c₁,c₂,c₃⟩ := hf
  unfold extra
  linarith only [total,c₀,c₁,c₂,c₃]

private theorem some_seed {f : Mask → ℕ} (h : extra f = 2) : ∃ j, qualifies f j := by
  by_contra! none
  unfold extra at h
  have h0 : ¬(1 ≤ f 7) := by simpa (config := {decide := true}) [qualifies,show firstMask 0 = 7 from rfl,show secondMask 0 = 0 from rfl] using none 0
  have h1 : ¬(1 ≤ f 11) := by simpa (config := {decide := true}) [qualifies,show firstMask 1 = 11 from rfl,show secondMask 1 = 0 from rfl] using none 1
  have h2 : ¬(1 ≤ f 13) := by simpa (config := {decide := true}) [qualifies,show firstMask 2 = 13 from rfl,show secondMask 2 = 0 from rfl] using none 2
  have h3 : ¬(1 ≤ f 14) := by simpa (config := {decide := true}) [qualifies,show firstMask 3 = 14 from rfl,show secondMask 3 = 0 from rfl] using none 3
  have h4 : ¬(2 ≤ f 3) := by simpa (config := {decide := true}) [qualifies,show firstMask 4 = 3 from rfl,show secondMask 4 = 3 from rfl] using none 4
  have h5 : ¬(1 ≤ f 3 ∧ 1 ≤ f 5) := by simpa (config := {decide := true}) [qualifies,show firstMask 5 = 3 from rfl,show secondMask 5 = 5 from rfl] using none 5
  have h6 : ¬(1 ≤ f 3 ∧ 1 ≤ f 6) := by simpa (config := {decide := true}) [qualifies,show firstMask 6 = 3 from rfl,show secondMask 6 = 6 from rfl] using none 6
  have h7 : ¬(1 ≤ f 3 ∧ 1 ≤ f 9) := by simpa (config := {decide := true}) [qualifies,show firstMask 7 = 3 from rfl,show secondMask 7 = 9 from rfl] using none 7
  have h8 : ¬(1 ≤ f 3 ∧ 1 ≤ f 10) := by simpa (config := {decide := true}) [qualifies,show firstMask 8 = 3 from rfl,show secondMask 8 = 10 from rfl] using none 8
  have h9 : ¬(1 ≤ f 3 ∧ 1 ≤ f 12) := by simpa (config := {decide := true}) [qualifies,show firstMask 9 = 3 from rfl,show secondMask 9 = 12 from rfl] using none 9
  have h10 : ¬(2 ≤ f 5) := by simpa (config := {decide := true}) [qualifies,show firstMask 10 = 5 from rfl,show secondMask 10 = 5 from rfl] using none 10
  have h11 : ¬(1 ≤ f 5 ∧ 1 ≤ f 6) := by simpa (config := {decide := true}) [qualifies,show firstMask 11 = 5 from rfl,show secondMask 11 = 6 from rfl] using none 11
  have h12 : ¬(1 ≤ f 5 ∧ 1 ≤ f 9) := by simpa (config := {decide := true}) [qualifies,show firstMask 12 = 5 from rfl,show secondMask 12 = 9 from rfl] using none 12
  have h13 : ¬(1 ≤ f 5 ∧ 1 ≤ f 10) := by simpa (config := {decide := true}) [qualifies,show firstMask 13 = 5 from rfl,show secondMask 13 = 10 from rfl] using none 13
  have h14 : ¬(1 ≤ f 5 ∧ 1 ≤ f 12) := by simpa (config := {decide := true}) [qualifies,show firstMask 14 = 5 from rfl,show secondMask 14 = 12 from rfl] using none 14
  have h15 : ¬(2 ≤ f 6) := by simpa (config := {decide := true}) [qualifies,show firstMask 15 = 6 from rfl,show secondMask 15 = 6 from rfl] using none 15
  have h16 : ¬(1 ≤ f 6 ∧ 1 ≤ f 9) := by simpa (config := {decide := true}) [qualifies,show firstMask 16 = 6 from rfl,show secondMask 16 = 9 from rfl] using none 16
  have h17 : ¬(1 ≤ f 6 ∧ 1 ≤ f 10) := by simpa (config := {decide := true}) [qualifies,show firstMask 17 = 6 from rfl,show secondMask 17 = 10 from rfl] using none 17
  have h18 : ¬(1 ≤ f 6 ∧ 1 ≤ f 12) := by simpa (config := {decide := true}) [qualifies,show firstMask 18 = 6 from rfl,show secondMask 18 = 12 from rfl] using none 18
  have h19 : ¬(2 ≤ f 9) := by simpa (config := {decide := true}) [qualifies,show firstMask 19 = 9 from rfl,show secondMask 19 = 9 from rfl] using none 19
  have h20 : ¬(1 ≤ f 9 ∧ 1 ≤ f 10) := by simpa (config := {decide := true}) [qualifies,show firstMask 20 = 9 from rfl,show secondMask 20 = 10 from rfl] using none 20
  have h21 : ¬(1 ≤ f 9 ∧ 1 ≤ f 12) := by simpa (config := {decide := true}) [qualifies,show firstMask 21 = 9 from rfl,show secondMask 21 = 12 from rfl] using none 21
  have h22 : ¬(2 ≤ f 10) := by simpa (config := {decide := true}) [qualifies,show firstMask 22 = 10 from rfl,show secondMask 22 = 10 from rfl] using none 22
  have h23 : ¬(1 ≤ f 10 ∧ 1 ≤ f 12) := by simpa (config := {decide := true}) [qualifies,show firstMask 23 = 10 from rfl,show secondMask 23 = 12 from rfl] using none 23
  have h24 : ¬(2 ≤ f 12) := by simpa (config := {decide := true}) [qualifies,show firstMask 24 = 12 from rfl,show secondMask 24 = 12 from rfl] using none 24
  by_cases p3 : 1 ≤ f 3
  · have z5 : ¬ (1 ≤ f 5) := fun hb => h5 ⟨p3,hb⟩
    have z6 : ¬ (1 ≤ f 6) := fun hb => h6 ⟨p3,hb⟩
    have z9 : ¬ (1 ≤ f 9) := fun hb => h7 ⟨p3,hb⟩
    have z10 : ¬ (1 ≤ f 10) := fun hb => h8 ⟨p3,hb⟩
    have z12 : ¬ (1 ≤ f 12) := fun hb => h9 ⟨p3,hb⟩
    clear h5 h6 h7 h8 h9 h11 h12 h13 h14 h16 h17 h18 h20 h21 h23 none
    omega
  by_cases p5 : 1 ≤ f 5
  · have z6 : ¬ (1 ≤ f 6) := fun hb => h11 ⟨p5,hb⟩
    have z9 : ¬ (1 ≤ f 9) := fun hb => h12 ⟨p5,hb⟩
    have z10 : ¬ (1 ≤ f 10) := fun hb => h13 ⟨p5,hb⟩
    have z12 : ¬ (1 ≤ f 12) := fun hb => h14 ⟨p5,hb⟩
    clear h5 h6 h7 h8 h9 h11 h12 h13 h14 h16 h17 h18 h20 h21 h23 none
    omega
  by_cases p6 : 1 ≤ f 6
  · have z9 : ¬ (1 ≤ f 9) := fun hb => h16 ⟨p6,hb⟩
    have z10 : ¬ (1 ≤ f 10) := fun hb => h17 ⟨p6,hb⟩
    have z12 : ¬ (1 ≤ f 12) := fun hb => h18 ⟨p6,hb⟩
    clear h5 h6 h7 h8 h9 h11 h12 h13 h14 h16 h17 h18 h20 h21 h23 none
    omega
  by_cases p9 : 1 ≤ f 9
  · have z10 : ¬ (1 ≤ f 10) := fun hb => h20 ⟨p9,hb⟩
    have z12 : ¬ (1 ≤ f 12) := fun hb => h21 ⟨p9,hb⟩
    clear h5 h6 h7 h8 h9 h11 h12 h13 h14 h16 h17 h18 h20 h21 h23 none
    omega
  by_cases p10 : 1 ≤ f 10
  · have z12 : ¬ (1 ≤ f 12) := fun hb => h23 ⟨p10,hb⟩
    clear h5 h6 h7 h8 h9 h11 h12 h13 h14 h16 h17 h18 h20 h21 h23 none
    omega
  by_cases p12 : 1 ≤ f 12
  · clear h5 h6 h7 h8 h9 h11 h12 h13 h14 h16 h17 h18 h20 h21 h23 none
    omega
  clear h5 h6 h7 h8 h9 h11 h12 h13 h14 h16 h17 h18 h20 h21 h23 none
  omega

private theorem dominance {f : Mask → ℕ} {j : Fin 25} (ok : qualifies f j)
    (m : Mask) (hm : rare m = true) : counts (labelled j) m ≤ f m := by
  rw [(certified_rows j).2.2 m hm]
  have ne : m ≠ 0 := by rintro rfl; exact (by decide : rare 0 ≠ true) hm
  unfold qualifies at ok
  unfold marks
  by_cases a : firstMask j = m
  · rw [a] at ok ⊢
    by_cases b : secondMask j = m
    · simpa [b] using (show 2 ≤ f m by simpa [b] using ok)
    · simpa [b] using (show 1 ≤ f m from (ite_eq_right (Ne.symm b) ▸ ok).1)
  · by_cases b : secondMask j = m
    · rw [b,ite_eq_right a] at ok
      simpa [a,b] using ok.2.resolve_left ne
    · simp [a,b]

private theorem complete_counts {f g : Mask → ℕ} (hf : margins f) (hg : margins g)
    (dom : ∀ m, rare m = true → g m ≤ f m) : f = g := by
  have sf := budget hf
  have sg := budget hg
  unfold extra at sf sg
  have h3 := dom 3 (by decide)
  have h5 := dom 5 (by decide)
  have h6 := dom 6 (by decide)
  have h7 := dom 7 (by decide)
  have h9 := dom 9 (by decide)
  have h10 := dom 10 (by decide)
  have h11 := dom 11 (by decide)
  have h12 := dom 12 (by decide)
  have h13 := dom 13 (by decide)
  have h14 := dom 14 (by decide)
  have h15 := dom 15 (by decide)
  obtain ⟨d3,v3⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨d5,v5⟩ := Nat.exists_eq_add_of_le h5
  obtain ⟨d6,v6⟩ := Nat.exists_eq_add_of_le h6
  obtain ⟨d7,v7⟩ := Nat.exists_eq_add_of_le h7
  obtain ⟨d9,v9⟩ := Nat.exists_eq_add_of_le h9
  obtain ⟨d10,v10⟩ := Nat.exists_eq_add_of_le h10
  obtain ⟨d11,v11⟩ := Nat.exists_eq_add_of_le h11
  obtain ⟨d12,v12⟩ := Nat.exists_eq_add_of_le h12
  obtain ⟨d13,v13⟩ := Nat.exists_eq_add_of_le h13
  obtain ⟨d14,v14⟩ := Nat.exists_eq_add_of_le h14
  obtain ⟨d15,v15⟩ := Nat.exists_eq_add_of_le h15
  have mass := sf.trans sg.symm
  rw [v3,v5,v6,v7,v9,v10,v11,v12,v13,v14,v15] at mass
  have same : f 3 = g 3 ∧ f 5 = g 5 ∧ f 6 = g 6 ∧ f 7 = g 7 ∧ f 9 = g 9 ∧ f 10 = g 10 ∧ f 11 = g 11 ∧ f 12 = g 12 ∧ f 13 = g 13 ∧ f 14 = g 14 ∧ f 15 = g 15 := by
    rw [v3,v5,v6,v7,v9,v10,v11,v12,v13,v14,v15]
    clear * - mass
    repeat' constructor <;> omega
  obtain ⟨e3,e5,e6,e7,e9,e10,e11,e12,e13,e14,e15⟩ := same
  obtain ⟨zf,_,f₀,f₁,f₂,f₃⟩ := hf
  obtain ⟨zg,_,g₀,g₁,g₂,g₃⟩ := hg
  simp only [e3,e5,e6,e7,e9,e10,e11,e12,e13,e14,e15] at f₀ f₁ f₂ f₃
  have e1 : f 1 = g 1 := by
    clear * - f₀ g₀
    omega
  have e2 : f 2 = g 2 := by
    clear * - f₁ g₁
    omega
  have e4 : f 4 = g 4 := by
    clear * - f₂ g₂
    omega
  have e8 : f 8 = g 8 := by
    clear * - f₃ g₃
    omega
  have e0 := zf.trans zg.symm
  funext i
  fin_cases i <;> assumption

private theorem realize_counts {s t : Profile} (h : counts s = counts t) :
    ∃ e : Equiv.Perm (Fin 38), ∀ w, s w = t (e w) := by
  classical
  let f (w : Fin 38) := encode (s w)
  let g (w : Fin 38) := encode (t w)
  have fib (m : Mask) : Fintype.card {w : Fin 38 // f w = m} =
      Fintype.card {w : Fin 38 // g w = m} := by
    simpa [Fintype.card_subtype,counts,f,g] using congrFun h m
  let per (m : Mask) := Fintype.equivOfCardEq (fib m)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight per).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e,fun w => ?_⟩
  have hm : g (e w) = f w := (per (f w) ⟨w,rfl⟩).property
  simpa only [g,f,roundtrip] using congrArg decode hm.symm

private theorem transport {s : Profile} {j : Fin 25} (r : residual s)
    (e : Equiv.Perm (Fin 38)) (labels : ∀ w, labelled j w = s (e w)) :
    residual (layout (kind j)) := by
  classical
  obtain ⟨D,cap,cov⟩ := r
  refine ⟨fun i => (D i).map e.symm.toEmbedding, fun i => by simpa using cap i, ?_⟩
  intro u v ne dis
  have dd : Disjoint (s (e u)) (s (e v)) := by
    rw [← labels u,← labels v]
    refine disjoint_left.mpr fun m hu hv => ?_
    obtain ⟨i,hi,im⟩ := mem_image.mp hu
    obtain ⟨k,hk,km⟩ := mem_image.mp hv
    exact disjoint_left.mp dis hi (((certified_rows j).1 (km.trans im.symm)) ▸ hk)
  obtain ⟨k,hu,hv⟩ := cov _ _ (e.injective.ne ne) dd
  exact ⟨k,mem_map.mpr ⟨e u,hu,e.symm_apply_apply u⟩,
    mem_map.mpr ⟨e v,hv,e.symm_apply_apply v⟩⟩

set_option maxRecDepth 8000 in
theorem layout_balanced : ∀ c, balanced (layout c) := by unfold balanced; decide +kernel

/-- Four explicitly numbered residual feasibility problems exhaust arbitrary
fifteen-block covers, including small blocks and repeated incidence patterns. -/
theorem feasible_iff_four_layouts : Feasible 40 12 15 ↔ ∃ c : Fin 4, residual (layout c) := by
  constructor
  · intro cover
    obtain ⟨s,bal,sol⟩ := feasible_iff_residual.mp cover
    have marginsS := profile_margins bal
    obtain ⟨j,hj⟩ := some_seed (budget marginsS)
    have h := complete_counts marginsS (profile_margins (certified_rows j).2.1) (dominance hj)
    obtain ⟨e,labels⟩ := realize_counts h.symm
    exact ⟨kind j,transport sol e labels⟩
  · rintro ⟨c,sol⟩
    exact feasible_iff_residual.mpr ⟨layout c,layout_balanced c,sol⟩

#print axioms feasible_iff_four_layouts
end CoverForty.DoubledAnchor
