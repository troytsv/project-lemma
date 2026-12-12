import ChartCoverage
import ChartPhysical

namespace ChartProof

open Finset ChartSolve ChartPhys
set_option maxRecDepth 12000

def rows : Finset W := (forms ×ˢ forms).image (fun ab => ChartPhys.sub ab.1 ab.2)
def proj (r : W) := if r.2.1 = 0 then PrimeChart.projectY r else PrimeChart.projectX r
def pivot (r : W) := if r.2.1 = 0 then r.2.2 else r.2.1
def lo (r : W) : ℤ :=
  let v := 3 * pivot r
  2 * min (min 0 v) (-r.1) - max (max 0 v) (-r.1)

def LineOK (r : W) : Prop :=
  (∀ a ∈ forms, lo r ≤ (proj r a).1 ∧ (proj r a).1 ≤ lo r + 27) ∧
  (pivot r = 0 ∨ (∃ b ∈ forbidden, proj r b = (0,0,0)) ∨ 21 < (forms.image (proj r)).card)

def Small {p : ℕ} (x y : ZMod p) : Prop :=
  (physical x y).card = 5 ∧ APFree (physical x y) ∧ (reflections (physical x y)).card ≤ 21

def rawCandidates (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  ((rows ×ˢ rows).filter (fun rs => det rs.1 rs.2 ≠ 0)).image
    (fun rs => ((numeratorX rs.1 rs.2 : ZMod p) / (det rs.1 rs.2 : ZMod p),
                (numeratorY rs.1 rs.2 : ZMod p) / (det rs.1 rs.2 : ZMod p)))

def accepted (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  (rawCandidates p).filter fun z => (physical z.1 z.2).card = 5 ∧
    (∀ a ∈ physical z.1 z.2, ∀ b ∈ physical z.1 z.2, ∀ c ∈ physical z.1 z.2,
      a+c = 2*b → a = b) ∧ (reflections (physical z.1 z.2)).card ≤ 21

private theorem row_mem {a b : W} (ha : a ∈ forms) (hb : b ∈ forms) :
    ChartPhys.sub a b ∈ rows :=
  mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩

private theorem cast_separate {p : ℕ} (hp : 27 < p) {a b l : ℤ}
    (ha : l ≤ a ∧ a ≤ l+27) (hb : l ≤ b ∧ b ≤ l+27) (hne : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  have hlt : (a-b).natAbs ≤ 27 := by
    rcases Int.natAbs_eq (a-b) with h | h <;> omega
  have hc := intCast_ne_zero_of_natAbs_le_27 hp (sub_ne_zero.mpr hne) hlt
  simpa only [Int.cast_sub, sub_ne_zero] using hc

private theorem det_bound {r s : W}
    (hr : r.1.natAbs ≤ 9 ∧ r.2.1.natAbs ≤ 3 ∧ r.2.2.natAbs ≤ 3)
    (hs : s.1.natAbs ≤ 9 ∧ s.2.1.natAbs ≤ 3 ∧ s.2.2.natAbs ≤ 3) :
    (det r s).natAbs ≤ 27 := by
  have h := Int.natAbs_sub_le (r.2.1*s.2.2) (r.2.2*s.2.1)
  rw [Int.natAbs_mul, Int.natAbs_mul] at h
  exact h.trans (le_trans (Nat.add_le_add (Nat.mul_le_mul hr.2.1 hs.2.2)
    (Nat.mul_le_mul hr.2.2 hs.2.1)) (by decide))

attribute [local irreducible] ChartPhys.physical ChartPhys.reflections
  ChartPhys.forms ChartPhys.forbidden

theorem cover_with_checks {p : ℕ} [Fact p.Prime] (hp : 27 < p)
    (hcard : forms.card = 24)
    (bounds : ∀ r ∈ rows, r.1.natAbs ≤ 9 ∧ r.2.1.natAbs ≤ 3 ∧ r.2.2.natAbs ≤ 3)
    (lines : ∀ r ∈ rows, LineOK r) (x y : ZMod p) :
    Small x y ↔ (x,y) ∈ accepted p := by
  have haMem : (x,y) ∈ accepted p ↔ (x,y) ∈ rawCandidates p ∧ Small x y :=
    Finset.mem_filter
  rw [haMem]
  constructor
  · rintro hphys
    refine ⟨?_, hphys⟩
    have hc := hphys.1
    have hf := hphys.2.1
    have hsmall := hphys.2.2
    have hsmall' : (forms.image (fun f => PrimeChart.ev f x y)).card ≤ 21 := by
      change (forms.image (fun f => ChartSolve.ev f x y)).card ≤ 21
      rwa [forms_image]
    obtain ⟨a,ha,b,hb,hab,hab0⟩ := PrimeChart.firstCollision hsmall' (by rw [hcard]; decide : 21 < forms.card)
    let r := ChartPhys.sub a b
    have hmem : r ∈ rows := row_mem ha hb
    have hzero : PrimeChart.ev r x y = 0 := hab0
    have hr := bounds r hmem
    have hnon : r ≠ (0,0,0) := by
      intro hh
      have heq : a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 := by
        simpa [r, ChartPhys.sub, Prod.mk.injEq, sub_eq_zero] using hh
      exact hab (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2))
    have hpiv : pivot r ≠ 0 := by
      intro h
      have h1 : r.2.1 = 0 := by by_contra h1; simp [pivot,h1] at h
      have h2 : r.2.2 = 0 := by simpa [pivot,h1] using h
      have h0 : (r.1 : ZMod p) = 0 := by simpa [PrimeChart.ev,h1,h2] using hzero
      have hn : r.1 ≠ 0 := by
        intro h3
        exact hnon (Prod.ext h3 (Prod.ext h1 h2))
      exact intCast_ne_zero_of_natAbs_le_27 hp hn (hr.1.trans (by decide)) h0
    have hpivBound : (pivot r).natAbs ≤ 27 := by
      unfold pivot
      split <;> omega
    have hpivF := intCast_ne_zero_of_natAbs_le_27 (p := p) hp hpiv hpivBound
    obtain ⟨hwidth, hline⟩ := lines r hmem
    have hlarge : 21 < (forms.image (proj r)).card := by
      rcases hline with hz | ⟨d, hd, hz⟩ | hgood
      · exact (hpiv hz).elim
      · have he : PrimeChart.ev (proj r d) x y = (pivot r : ZMod p)*PrimeChart.ev d x y := by
          by_cases h : r.2.1 = 0
          · simpa [proj,pivot,h] using (PrimeChart.ev_projectY (a := d) hzero)
          · simpa [proj,pivot,h] using (PrimeChart.ev_projectX (a := d) hzero)
        rw [hz] at he
        have hm : (pivot r : ZMod p)*PrimeChart.ev d x y = 0 := by
          simpa [PrimeChart.ev] using he.symm
        exact (forbidden_ne_zero hc hf hd ((mul_eq_zero.mp hm).resolve_left hpivF)).elim
      · exact hgood
    have hsep : ∀ c ∈ forms, ∀ d ∈ forms, (proj r c).1 ≠ (proj r d).1 →
        ((proj r c).1 : ZMod p) ≠ ((proj r d).1 : ZMod p) := by
      intro c hc' d hd'; exact cast_separate hp (hwidth c hc') (hwidth d hd')
    have hnext : ∃ c ∈ forms, ∃ d ∈ forms, PrimeChart.ev (PrimeChart.sub c d) x y = 0 ∧
        PrimeChart.det r (PrimeChart.sub c d) ≠ 0 := by
      by_cases h : r.2.1 = 0
      · have pr : proj r = PrimeChart.projectY r := by simp [proj,h]
        rw [pr] at hlarge hsep
        exact PrimeChart.nextCollisionY hzero hsmall' hlarge (fun c hc' d hd' _ => hsep c hc' d hd')
      · have pr : proj r = PrimeChart.projectX r := by simp [proj,h]
        rw [pr] at hlarge hsep
        exact PrimeChart.nextCollisionX hzero hsmall' hlarge (fun c hc' d hd' _ => hsep c hc' d hd')
    obtain ⟨c,hc',d,hd',hz,hdet⟩ := hnext
    let s := ChartPhys.sub c d
    have hsmem : s ∈ rows := row_mem hc' hd'
    obtain ⟨hx,hy⟩ := reconstruct (f:=r) (g:=s) hp hdet (det_bound hr (bounds s hsmem)) hzero hz
    exact mem_image.mpr ⟨(r,s), mem_filter.mpr ⟨mem_product.mpr ⟨hmem,hsmem⟩,hdet⟩,
      Prod.ext hx.symm hy.symm⟩
  · intro h
    exact h.2

end ChartProof
