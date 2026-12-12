import ChartProof

namespace ChartWidth

open Finset ChartSolve

private def dot (w a : W) : ℤ := w.1*a.1 + w.2.1*a.2.1 + w.2.2*a.2.2

private theorem dot_refl (w a b : W) :
    dot w (ChartPhys.refl a b) = 2*dot w a - dot w b := by
  simp only [dot, ChartPhys.refl]
  ring

private theorem dot_sub (w a b : W) :
    dot w (ChartPhys.sub a b) = dot w a - dot w b := by
  simp only [dot, ChartPhys.sub]
  ring

private theorem point_bounds (w : W) (L U : ℤ)
    (h0 : L ≤ 0 ∧ 0 ≤ U) (h1 : L ≤ w.1 ∧ w.1 ≤ U)
    (h3 : L ≤ 3*w.1 ∧ 3*w.1 ≤ U)
    (hx : L ≤ w.2.1 ∧ w.2.1 ≤ U) (hy : L ≤ w.2.2 ∧ w.2.2 ≤ U) :
    ∀ a ∈ ChartPhys.pts, L ≤ dot w a ∧ dot w a ≤ U := by
  intro a ha
  simp only [ChartPhys.pts, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · simpa [dot] using h0
  · simpa [dot] using h1
  · simpa [dot, mul_comm] using h3
  · simpa [dot] using hx
  · simpa [dot] using hy

private theorem form_bounds (w : W) {L U : ℤ}
    (hp : ∀ a ∈ ChartPhys.pts, L ≤ dot w a ∧ dot w a ≤ U) :
    ∀ a ∈ ChartPhys.forms, 2*L-U ≤ dot w a ∧ dot w a ≤ 2*U-L := by
  intro a ha
  obtain ⟨⟨b,c⟩,hbc,rfl⟩ := mem_image.mp ha
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  have hb' := hp b hb
  have hc' := hp c hc
  change 2*L-U ≤ dot w (ChartPhys.refl b c) ∧ dot w (ChartPhys.refl b c) ≤ 2*U-L
  rw [dot_refl]
  omega

private theorem row_bounds (w : W) {U : ℤ}
    (hp : ∀ a ∈ ChartPhys.pts, 0 ≤ dot w a ∧ dot w a ≤ U) :
    ∀ r ∈ ChartProof.rows, -(3*U) ≤ dot w r ∧ dot w r ≤ 3*U := by
  intro r hr
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hr
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have ha' := form_bounds w hp a ha
  have hb' := form_bounds w hp b hb
  change -(3*U) ≤ dot w (ChartPhys.sub a b) ∧ dot w (ChartPhys.sub a b) ≤ 3*U
  rw [dot_sub]
  omega

private theorem abs_le {z : ℤ} {n : ℕ} (h : -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ)) : z.natAbs ≤ n := by
  rcases Int.natAbs_eq z with hz | hz <;> omega

theorem formsCard : ChartPhys.forms.card = 24 := by decide +kernel

theorem bounds : ∀ r ∈ ChartProof.rows,
    r.1.natAbs ≤ 9 ∧ r.2.1.natAbs ≤ 3 ∧ r.2.2.natAbs ≤ 3 := by
  intro r hr
  refine ⟨abs_le ?_, abs_le ?_, abs_le ?_⟩
  · have h := row_bounds (1,0,0) (point_bounds (1,0,0) 0 3
      (by decide) (by decide) (by decide) (by decide) (by decide)) r hr
    simpa [dot] using h
  · have h := row_bounds (0,1,0) (point_bounds (0,1,0) 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide)) r hr
    simpa [dot] using h
  · have h := row_bounds (0,0,1) (point_bounds (0,0,1) 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide)) r hr
    simpa [dot] using h

private def projectionWeight (r : W) : W :=
  if r.2.1 = 0 then (r.2.2, 0, -r.1) else (r.2.1, -r.1, 0)

private theorem proj_const (r a : W) :
    (ChartProof.proj r a).1 = dot (projectionWeight r) a := by
  by_cases h : r.2.1 = 0 <;>
    simp [ChartProof.proj, projectionWeight, h, PrimeChart.projectX, PrimeChart.projectY,
      PrimeChart.sub, PrimeChart.scale, dot] <;> ring

private theorem sum_bound {r : W} (hr : r ∈ ChartProof.rows) :
    -9 ≤ 3*ChartProof.pivot r+r.1 ∧ 3*ChartProof.pivot r+r.1 ≤ 9 := by
  by_cases h : r.2.1 = 0
  · have h' := row_bounds (1,0,3) (point_bounds (1,0,3) 0 3
      (by decide) (by decide) (by decide) (by decide) (by decide)) r hr
    simpa [dot, ChartProof.pivot, h, add_comm] using h'
  · have h' := row_bounds (1,3,0) (point_bounds (1,3,0) 0 3
      (by decide) (by decide) (by decide) (by decide) (by decide)) r hr
    simpa [dot, ChartProof.pivot, h, add_comm] using h'

theorem width : ∀ r ∈ ChartProof.rows, ∀ a ∈ ChartPhys.forms,
    ChartProof.lo r ≤ (ChartProof.proj r a).1 ∧
    (ChartProof.proj r a).1 ≤ ChartProof.lo r + 27 := by
  intro r hr a ha
  let w := projectionWeight r
  let c := r.1
  let k := ChartProof.pivot r
  let L := min (min 0 (3*k)) (-c)
  let U := max (max 0 (3*k)) (-c)
  have h0 : L ≤ 0 ∧ 0 ≤ U := by dsimp [L,U]; omega
  have h3 : L ≤ 3*k ∧ 3*k ≤ U := by dsimp [L,U]; omega
  have hneg : L ≤ -c ∧ -c ≤ U := by dsimp [L,U]; omega
  have h1 : L ≤ k ∧ k ≤ U := by omega
  have hw1 : w.1 = k := by
    unfold w projectionWeight k ChartProof.pivot
    split <;> rfl
  have hx : L ≤ w.2.1 ∧ w.2.1 ≤ U := by
    unfold w projectionWeight
    split
    · exact h0
    · exact hneg
  have hy : L ≤ w.2.2 ∧ w.2.2 ≤ U := by
    unfold w projectionWeight
    split
    · exact hneg
    · exact h0
  have hpoint := point_bounds w L U h0 (by simpa only [hw1] using h1)
    (by simpa only [hw1] using h3) hx hy
  have hform := form_bounds w hpoint a ha
  have hc : -9 ≤ c ∧ c ≤ 9 := by
    have h := (bounds r hr).1
    change c.natAbs ≤ 9 at h
    rcases Int.natAbs_eq c with hz | hz <;> omega
  have hkAbs : k.natAbs ≤ 3 := by
    have h := (bounds r hr).2
    unfold k ChartProof.pivot
    split
    · exact h.2
    · exact h.1
  have hk : -9 ≤ 3*k ∧ 3*k ≤ 9 := by
    rcases Int.natAbs_eq k with hz | hz <;> omega
  have hsum : -9 ≤ 3*k+c ∧ 3*k+c ≤ 9 := sum_bound hr
  have hwidth : U-L ≤ 9 := by dsimp [U,L]; omega
  rw [proj_const]
  change 2*L-U ≤ dot w a ∧ dot w a ≤ 2*L-U+27
  omega

end ChartWidth
