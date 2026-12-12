import GData
import ChartProof
import Proof2

open Finset ChartSolve

namespace Geo

private def differences (points : Finset W) : Finset W :=
  (points ×ˢ points).image fun q => ChartPhys.sub q.1 q.2

private def chartRows (points : Finset W) : Finset W :=
  let out := (points ×ˢ points).image fun q => ChartPhys.refl q.1 q.2
  (out ×ˢ out).image fun q => ChartPhys.sub q.1 q.2

private theorem row_split {points : Finset W} {r : W} (hr : r ∈ chartRows points) :
    ∃ u ∈ differences points, ∃ v ∈ differences points,
      r = ChartPhys.sub (PrimeChart.scale 2 u) v := by
  obtain ⟨⟨f,g⟩, hfg, rfl⟩ := mem_image.mp hr
  obtain ⟨hf,hg⟩ := mem_product.mp hfg
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hf
  obtain ⟨⟨c,d⟩, hcd, rfl⟩ := mem_image.mp hg
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  refine ⟨ChartPhys.sub a c, mem_image.mpr ⟨(a,c), mem_product.mpr ⟨ha,hc⟩, rfl⟩,
    ChartPhys.sub b d, mem_image.mpr ⟨(b,d), mem_product.mpr ⟨hb,hd⟩, rfl⟩, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [ChartPhys.sub, ChartPhys.refl, PrimeChart.scale] <;> ring

private theorem orient {D : Finset W} {a : W} (h : a ∈ D ∨ opposite a ∈ D) :
    ∃ b ∈ D, ∃ k : ℤ, k.natAbs = 1 ∧ a = PrimeChart.scale k b := by
  rcases h with h | h
  · exact ⟨a, h, 1, rfl, by simp [PrimeChart.scale]⟩
  · exact ⟨opposite a, h, -1, rfl, by simp [PrimeChart.scale, opposite]⟩

private theorem height_scale (k l m : ℤ) (a b c : W) :
    height (PrimeChart.scale k a) (PrimeChart.scale l b) (PrimeChart.scale m c) =
      k*l*m * height a b c := by
  simp only [height, det, numeratorX, numeratorY, PrimeChart.scale]
  ring

private theorem small_differences {points D : Finset W}
    (covered : ∀ a ∈ points, ∀ b ∈ points, ChartPhys.sub a b ∈ D ∨ opposite (ChartPhys.sub a b) ∈ D)
    (small : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, (height a b c).natAbs ≤ 3)
    {a b c : W} (ha : a ∈ differences points) (hb : b ∈ differences points)
    (hc : c ∈ differences points) : (height a b c).natAbs ≤ 3 := by
  have choose_sign (u : W) (hu : u ∈ differences points) :
      ∃ v ∈ D, ∃ k : ℤ, k.natAbs = 1 ∧ u = PrimeChart.scale k v := by
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hu
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact orient (covered x hx y hy)
  obtain ⟨a',ha',k,hk,rfl⟩ := choose_sign _ ha
  obtain ⟨b',hb',l,hl,rfl⟩ := choose_sign _ hb
  obtain ⟨c',hc',m,hm,rfl⟩ := choose_sign _ hc
  simpa only [height_scale, Int.natAbs_mul, hk, hl, hm, one_mul] using small a' ha' b' hb' c' hc'

private theorem height_sub (a b r s : W) : height a r s - height b r s = height (ChartPhys.sub a b) r s := by
  simp only [height, ChartPhys.sub]
  ring

private theorem height_expand (a u v w z : W) :
    height a (ChartPhys.sub (PrimeChart.scale 2 u) v) (ChartPhys.sub (PrimeChart.scale 2 w) z) =
      4*height a u w - 2*height a u z - 2*height a v w + height a v z := by
  simp only [height, det, numeratorX, numeratorY, ChartPhys.sub, PrimeChart.scale]
  ring

private theorem bound_combination {a b c d : ℤ} (ha : a.natAbs ≤ 3) (hb : b.natAbs ≤ 3)
    (hc : c.natAbs ≤ 3) (hd : d.natAbs ≤ 3) : (4*a - 2*b - 2*c + d).natAbs ≤ 27 := by
  have h1 := Int.natAbs_sub_le (4*a) (2*b)
  have h2 := Int.natAbs_sub_le (4*a - 2*b) (2*c)
  have h3 := Int.natAbs_add_le (4*a - 2*b - 2*c) d
  norm_num [Int.natAbs_mul] at h1 h2
  omega

private theorem angular_bound {points D : Finset W}
    (covered : ∀ a ∈ points, ∀ b ∈ points, ChartPhys.sub a b ∈ D ∨ opposite (ChartPhys.sub a b) ∈ D)
    (small : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, (height a b c).natAbs ≤ 3)
    {r s a b : W} (hr : r ∈ chartRows points) (hs : s ∈ chartRows points)
    (ha : a ∈ points) (hb : b ∈ points) : (height a r s - height b r s).natAbs ≤ 27 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := row_split hr
  obtain ⟨w,hw,z,hz,rfl⟩ := row_split hs
  have hab : ChartPhys.sub a b ∈ differences points :=
    mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩
  rw [height_sub, height_expand]
  exact bound_combination (small_differences covered small hab hu hw)
    (small_differences covered small hab hu hz) (small_differences covered small hab hv hw)
    (small_differences covered small hab hv hz)

theorem one_bound {r s a b : W} (hr : r ∈ ChartProof.rows) (hs : s ∈ ChartProof.rows)
    (ha : a ∈ ChartPhys.pts) (hb : b ∈ ChartPhys.pts) : (height a r s - height b r s).natAbs ≤ 27 :=
  angular_bound one_covered one_small hr hs ha hb

theorem two_bound {r s a b : W} (hr : r ∈ Proof2.rows) (hs : s ∈ Proof2.rows)
    (ha : a ∈ Phys2.pts) (hb : b ∈ Phys2.pts) : (height a r s - height b r s).natAbs ≤ 27 :=
  angular_bound two_covered two_small hr hs ha hb

#print axioms Geo.one_bound
#print axioms Geo.two_bound

end Geo
