import ChartCoverage
import Phys2

namespace Proof2

open Finset ChartSolve Phys2
set_option maxRecDepth 12000

def rows : Finset W := (forms ×ˢ forms).image (fun ab => Phys2.sub ab.1 ab.2)
def proj (r : W) := if r.2.2 = 0 then PrimeChart.projectX r else PrimeChart.projectY r
def pivot (r : W) := if r.2.2 = 0 then r.2.1 else r.2.2

def LineOK (r : W) : Prop :=
  pivot r = 0 ∨ (∃ b ∈ forbidden, proj r b = (0,0,0)) ∨
    (21 < (forms.image (proj r)).card ∧
      ∃ l : ℤ, (∀ a ∈ forms, l ≤ (proj r a).1 ∧ (proj r a).1 ≤ l + 24) ∧
        ((∀ a ∈ forms, (proj r a).1 ≤ l + 22) ∨
          (∀ a ∈ forms, (proj r a).1 ≠ l + 1 ∧ (proj r a).1 ≠ l + 23)))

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
    Phys2.sub a b ∈ rows :=
  mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩

theorem intCast_ne_zero_of_natAbs_lt {p : ℕ} {d : ℤ} (hne : d ≠ 0)
    (hb : d.natAbs < p) : (d : ZMod p) ≠ 0 := by
  intro hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz
  have hnat : p ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv)
  exact (Nat.not_le_of_gt hb) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat)

private theorem cast_ne_zero_at_endpoint {p : ℕ} [Fact p.Prime] (hp : 22 < p)
    {d : ℤ} (hne : d ≠ 0) (hb : d.natAbs ≤ 24) (h23 : d.natAbs ≠ 23) :
    (d : ZMod p) ≠ 0 := by
  by_cases hlt : d.natAbs < p
  · exact intCast_ne_zero_of_natAbs_lt hne hlt
  · have hp_ne24 : p ≠ 24 := by
      intro he
      have hprime : p.Prime := Fact.out
      rw [he] at hprime
      exact (by decide : ¬ (24 : ℕ).Prime) hprime
    have hp_eq : p = 23 := by omega
    subst p
    have habs : d.natAbs = 24 := by omega
    intro hz
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd d 23).mp hz
    have hnat : 23 ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv)
    rw [habs] at hnat
    exact (by decide : ¬ (23 : ℕ) ∣ 24) hnat

private theorem cast_separate {p : ℕ} [Fact p.Prime] (hp : 22 < p) {a b l : ℤ}
    (ha : l ≤ a ∧ a ≤ l+24) (hb : l ≤ b ∧ b ≤ l+24)
    (hguard : (a ≤ l+22 ∧ b ≤ l+22) ∨
      ((a ≠ l+1 ∧ a ≠ l+23) ∧ (b ≠ l+1 ∧ b ≠ l+23))) (hne : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  have hlt : (a-b).natAbs ≤ 24 := by
    rcases Int.natAbs_eq (a-b) with h | h <;> omega
  have h23 : (a-b).natAbs ≠ 23 := by
    intro he
    rcases Int.natAbs_eq (a-b) with h | h <;>
      rcases hguard with ⟨ha',hb'⟩ | ⟨⟨ha1,ha23⟩,⟨hb1,hb23⟩⟩ <;> omega
  have hc := cast_ne_zero_at_endpoint hp (sub_ne_zero.mpr hne) hlt h23
  simpa only [Int.cast_sub, sub_ne_zero] using hc

private theorem det_bound {r s : W}
    (hr : r.1.natAbs ≤ 6 ∧ r.2.1.natAbs ≤ 3 ∧ r.2.2.natAbs ≤ 3)
    (hs : s.1.natAbs ≤ 6 ∧ s.2.1.natAbs ≤ 3 ∧ s.2.2.natAbs ≤ 3) :
    (det r s).natAbs ≤ 18 := by
  have h := Int.natAbs_sub_le (r.2.1*s.2.2) (r.2.2*s.2.1)
  rw [Int.natAbs_mul, Int.natAbs_mul] at h
  exact h.trans (le_trans (Nat.add_le_add (Nat.mul_le_mul hr.2.1 hs.2.2)
    (Nat.mul_le_mul hr.2.2 hs.2.1)) (by decide))

attribute [local irreducible] Phys2.physical Phys2.reflections
  Phys2.forms Phys2.forbidden

theorem cover_with_checks {p : ℕ} [Fact p.Prime] (hp : 22 < p)
    (hcard : forms.card = 24)
    (bounds : ∀ r ∈ rows, r.1.natAbs ≤ 6 ∧ r.2.1.natAbs ≤ 3 ∧ r.2.2.natAbs ≤ 3)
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
    let r := Phys2.sub a b
    have hmem : r ∈ rows := row_mem ha hb
    have hzero : PrimeChart.ev r x y = 0 := hab0
    have hr := bounds r hmem
    have hnon : r ≠ (0,0,0) := by
      intro hh
      have heq : a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 := by
        simpa [r, Phys2.sub, Prod.mk.injEq, sub_eq_zero] using hh
      exact hab (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2))
    have hpiv : pivot r ≠ 0 := by
      intro h
      have h2 : r.2.2 = 0 := by by_contra h2; simp [pivot,h2] at h
      have h1 : r.2.1 = 0 := by simpa [pivot,h2] using h
      have h0 : (r.1 : ZMod p) = 0 := by simpa [PrimeChart.ev,h1,h2] using hzero
      have hn : r.1 ≠ 0 := by
        intro h3
        exact hnon (Prod.ext h3 (Prod.ext h1 h2))
      exact intCast_ne_zero_of_natAbs_lt hn (hr.1.trans_lt (by omega : 6 < p)) h0
    have hpivBound : (pivot r).natAbs ≤ 3 := by
      unfold pivot
      split <;> omega
    have hpivF := intCast_ne_zero_of_natAbs_lt hpiv (hpivBound.trans_lt (by omega : 3 < p))
    obtain ⟨hlarge, l, hwidth, hguard⟩ : 21 < (forms.image (proj r)).card ∧
        ∃ l : ℤ, (∀ a ∈ forms, l ≤ (proj r a).1 ∧ (proj r a).1 ≤ l + 24) ∧
          ((∀ a ∈ forms, (proj r a).1 ≤ l + 22) ∨
            (∀ a ∈ forms, (proj r a).1 ≠ l + 1 ∧ (proj r a).1 ≠ l + 23)) := by
      rcases lines r hmem with hz | ⟨d, hd, hz⟩ | hgood
      · exact (hpiv hz).elim
      · have he : PrimeChart.ev (proj r d) x y = (pivot r : ZMod p)*PrimeChart.ev d x y := by
          by_cases h : r.2.2 = 0
          · simpa [proj,pivot,h] using (PrimeChart.ev_projectX (a := d) hzero)
          · simpa [proj,pivot,h] using (PrimeChart.ev_projectY (a := d) hzero)
        rw [hz] at he
        have hm : (pivot r : ZMod p)*PrimeChart.ev d x y = 0 := by
          simpa [PrimeChart.ev] using he.symm
        exact (forbidden_ne_zero hc hf hd ((mul_eq_zero.mp hm).resolve_left hpivF)).elim
      · exact hgood
    have hsep : ∀ c ∈ forms, ∀ d ∈ forms, (proj r c).1 ≠ (proj r d).1 →
        ((proj r c).1 : ZMod p) ≠ ((proj r d).1 : ZMod p) := by
      intro c hc' d hd' hne
      refine cast_separate hp (hwidth c hc') (hwidth d hd') ?_ hne
      rcases hguard with hshort | hend
      · exact Or.inl ⟨hshort c hc', hshort d hd'⟩
      · exact Or.inr ⟨hend c hc', hend d hd'⟩
    have hnext : ∃ c ∈ forms, ∃ d ∈ forms, PrimeChart.ev (PrimeChart.sub c d) x y = 0 ∧
        PrimeChart.det r (PrimeChart.sub c d) ≠ 0 := by
      by_cases h : r.2.2 = 0
      · have pr : proj r = PrimeChart.projectX r := by simp [proj,h]
        rw [pr] at hlarge hsep
        exact PrimeChart.nextCollisionX hzero hsmall' hlarge (fun c hc' d hd' _ => hsep c hc' d hd')
      · have pr : proj r = PrimeChart.projectY r := by simp [proj,h]
        rw [pr] at hlarge hsep
        exact PrimeChart.nextCollisionY hzero hsmall' hlarge (fun c hc' d hd' _ => hsep c hc' d hd')
    obtain ⟨c,hc',d,hd',hz,hdet⟩ := hnext
    let s := Phys2.sub c d
    have hsmem : s ∈ rows := row_mem hc' hd'
    have hdetZ : det r s ≠ 0 := hdet
    have hdetF := intCast_ne_zero_of_natAbs_lt hdetZ
      ((det_bound hr (bounds s hsmem)).trans_lt (by omega : 18 < p))
    obtain ⟨hx,hy⟩ := reconstruct_of_det_ne_zero (f:=r) (g:=s) hdetF hzero hz
    exact mem_image.mpr ⟨(r,s), mem_filter.mpr ⟨mem_product.mpr ⟨hmem,hsmem⟩,hdet⟩,
      Prod.ext hx.symm hy.symm⟩
  · intro h
    exact h.2

end Proof2
