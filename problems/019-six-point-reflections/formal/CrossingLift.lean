import CatalogueCross
import NoWrap

namespace Transfer019
open Finset
variable {p : ℕ}

def reduce (p : ℕ) (M : Finset ℤ) := M.image (fun x : ℤ => (x : ZMod p))

/-- Every integer law evaluated back at a base member is itself a base reflection. -/
private theorem law_lift {M : Finset ℤ} {f : ZMod p × ZMod p}
    (hf : f ∈ SixthCross.laws (reduce p M)) :
    ∃ c s : ℤ, f = ((c : ZMod p), (s : ZMod p)) ∧ -1 ≤ s ∧ s ≤ 2 ∧
      ∀ a ∈ M, c+s*a ∈ Modular019.reflections M := by
  obtain ⟨u,v⟩ := f
  simp only [SixthCross.laws, mem_union, mem_product, mem_singleton] at hf
  rcases hf with (((h | h) | h) | h)
  · obtain ⟨hu,rfl⟩ := h
    unfold reduce at hu
    rw [NoWrap.reflections_image] at hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    exact ⟨r,0,by simp,by decide,by decide,fun _ _ => by simpa using hr⟩
  · obtain ⟨hu,rfl⟩ := h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    refine ⟨2*x,-1,by simp,by decide,by decide,fun a ha => ?_⟩
    exact Modular019.mem_reflections.mpr ⟨x,hx,a,ha,by ring⟩
  · obtain ⟨hu,rfl⟩ := h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    refine ⟨-x,2,by simp,by decide,by decide,fun a ha => ?_⟩
    exact Modular019.mem_reflections.mpr ⟨a,ha,x,hx,by ring⟩
  · refine ⟨0,1,by simpa using h,by decide,by decide,fun a ha => ?_⟩
    exact Modular019.mem_reflections.mpr ⟨a,ha,a,ha,by ring⟩

def Width (M : Finset ℤ) (w : ℤ) : Prop := ∀ a ∈ M, ∀ b ∈ M, a-b ≤ w

theorem reflected_width {M : Finset ℤ} {w : ℤ} (h : Width M w) :
    Width (Modular019.reflections M) (3*w) := by
  intro r hr s hs
  obtain ⟨a,ha,b,hb,rfl⟩ := Modular019.mem_reflections.mp hr
  obtain ⟨c,hc,d,hd,rfl⟩ := Modular019.mem_reflections.mp hs
  have := h a ha c hc
  have := h d hd b hb
  omega

/-- A single crossing gives an integral model after multiplying by a signed 1, 2 or 3.
The two laws agree at z, so their difference at any x in the base is d*x−n. -/
theorem lift_root [Fact p.Prime] {M : Finset ℤ} {w : ℤ} {z : ZMod p}
    (hw0 : 0 ≤ w) (hw : Width M w) (hz : z ∈ SixthCross.roots (reduce p M)) :
    ∃ n d : ℤ, (d : ZMod p) ≠ 0 ∧ 1 ≤ d.natAbs ∧ d.natAbs ≤ 3 ∧
      (n : ZMod p) = (d : ZMod p)*z ∧ Width (insert n (M.image (fun x => d*x))) (3*w) := by
  obtain ⟨⟨f,g⟩,hpair,he⟩ := mem_image.mp hz
  obtain ⟨hpairs,hne⟩ := mem_filter.mp hpair
  obtain ⟨hf,hg⟩ := mem_product.mp hpairs
  obtain ⟨a,s,rfl,hs,hs',has⟩ := law_lift hf
  obtain ⟨b,t,rfl,ht,ht',hbt⟩ := law_lift hg
  have hd : ((s-t : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_sub]; exact sub_ne_zero.mpr hne
  have hdn : s-t ≠ 0 := by intro h; apply hd; rw [h,Int.cast_zero]
  have hcast : ((b-a : ℤ) : ZMod p) = ((s-t : ℤ) : ZMod p)*z := by
    rw [Int.cast_sub,Int.cast_sub,mul_comm]
    exact (div_eq_iff (sub_ne_zero.mpr hne)).mp he
  have r := reflected_width hw
  refine ⟨b-a,s-t,hd,by omega,by omega,hcast,?_⟩
  intro u hu v hv
  rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
  · omega
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have h := r _ (hbt y hy) _ (has y hy)
    rw [sub_mul]
    omega
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have h := r _ (has x hx) _ (hbt x hx)
    rw [sub_mul]
    omega
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have hxy := hw x hx y hy
    have hyx := hw y hy x hx
    rw [← mul_sub]
    have h1 : -3 ≤ s-t := by omega
    have h2 : s-t ≤ 3 := by omega
    generalize s-t = k at h1 h2 ⊢
    interval_cases k <;> omega

#print axioms lift_root
end Transfer019
