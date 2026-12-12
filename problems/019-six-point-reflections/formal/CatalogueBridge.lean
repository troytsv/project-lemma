import FiveCatalogue
import FiveStatistics
import ChartSolve
import Physical

namespace CatalogueBridge

open Finset

#check Reflection019.five_rigid

theorem integer_type {M : Finset ℤ} (hc : M.card = 5)
    (hf : Reflection019.ProgressionFree M) (hs : (Reflection019.reflections M).card ≤ 21) :
    ∃ b ∈ Reflection019.fiveCatalogue,
      Reflection019.HasAffineShape (Reflection019.asRational M) (Reflection019.asRational b.toFinset) :=
  Reflection019.five_rigid (by simpa using hc)
    ((Reflection019.progressionFree_cast_rat M).mpr hf) (by simpa using hs)

private theorem catalogue_anchor {b : List ℤ} (hb : b ∈ Reflection019.fiveCatalogue) :
    (0 : ℤ) ∈ b.toFinset ∧ ∃ n ∈ b.toFinset, 0 < n ∧ n ≤ 24 := by
  obtain ⟨_,_,hfirst,_,hc,_,_,hbdd⟩ := Reflection019.fiveCatalogue_member_spec hb
  have hzero : (0 : ℤ) ∈ b.toFinset := List.mem_toFinset.mpr (List.mem_of_getElem? hfirst)
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by omega : 1 < b.toFinset.card)
  refine ⟨hzero, ?_⟩
  by_cases h : u = 0
  · have hne : v ≠ 0 := fun hv0 => huv (h.trans hv0.symm)
    exact ⟨v,hv,lt_of_le_of_ne (hbdd v hv).1 hne.symm,(hbdd v hv).2⟩
  · exact ⟨u,hu,lt_of_le_of_ne (hbdd u hu).1 (fun hu0 => h hu0.symm),(hbdd u hu).2⟩

/-- An integer set of diameter at most 27 retains its catalogue affine type modulo any prime above 27. -/
theorem reduce_shape {p : ℕ} [Fact p.Prime] (hp : 27 < p) {M : Finset ℤ} {b : List ℤ}
    (hb : b ∈ Reflection019.fiveCatalogue) (hspan : ∀ m ∈ M, 0 ≤ m ∧ m ≤ 27)
    (hshape : Reflection019.HasAffineShape (Reflection019.asRational M)
      (Reflection019.asRational b.toFinset)) :
    Prime019.HasAffineShape (M.image (fun m : ℤ => (m : ZMod p)))
      (b.toFinset.image (fun n : ℤ => (n : ZMod p))) := by
  obtain ⟨t,d,hd,hShape⟩ := hshape
  have liftLabel (u : ℤ) (hu : u ∈ b.toFinset) :
      ∃ m ∈ M, (m : ℚ) = Reflection019.affine t d (u : ℚ) := by
    have hmem : Reflection019.affine t d (u : ℚ) ∈ Reflection019.asRational M := by
      rw [hShape]
      exact mem_image_of_mem _ (mem_image_of_mem (fun z : ℤ => (z : ℚ)) hu)
    exact mem_image.mp hmem
  obtain ⟨hb0,n,hn,hnpos,hnb⟩ := catalogue_anchor hb
  obtain ⟨m0,hm0,hm0q⟩ := liftLabel 0 hb0
  obtain ⟨m1,hm1,hm1q⟩ := liftLabel n hn
  have ht : (m0 : ℚ) = t := by simpa [Reflection019.affine] using hm0q
  let k : ℤ := m1-m0
  have hkq : (k : ℚ) = d*(n : ℚ) := by
    change (((m1-m0) : ℤ) : ℚ) = _
    rw [Int.cast_sub, hm1q, ht, Reflection019.affine]
    ring
  have hn0 : n ≠ 0 := hnpos.ne'
  have hk0 : k ≠ 0 := by
    intro he
    have hProd : d*(n : ℚ) ≠ 0 := mul_ne_zero hd (by exact_mod_cast hn0)
    exact hProd (by simpa [he] using hkq.symm)
  have hnAbs : n.natAbs ≤ 27 := by
    rcases Int.natAbs_eq n with h | h <;> omega
  have hkAbs : k.natAbs ≤ 27 := by
    have h1 := hspan m1 hm1
    have h0 := hspan m0 hm0
    dsimp [k]
    rcases Int.natAbs_eq (m1-m0) with h | h <;> omega
  have hnF : (n : ZMod p) ≠ 0 := ChartSolve.intCast_ne_zero_of_natAbs_le_27 hp hn0 hnAbs
  have hkF : (k : ZMod p) ≠ 0 := ChartSolve.intCast_ne_zero_of_natAbs_le_27 hp hk0 hkAbs
  let scale := (k : ZMod p)/(n : ZMod p)
  have hscale : scale ≠ 0 := div_ne_zero hkF hnF
  have modLabel (u m : ℤ) (hm : (m : ℚ) = Reflection019.affine t d (u : ℚ)) :
      (m : ZMod p) = Prime019.affine (m0 : ZMod p) scale (u : ZMod p) := by
    have hQ : (((m-m0 : ℤ) : ℚ))*(n : ℚ) = (k : ℚ)*(u : ℚ) := by
      rw [Int.cast_sub, hm, ht, hkq, Reflection019.affine]
      ring
    have hZ : (m-m0)*n = k*u := by exact_mod_cast hQ
    have hf : ((m : ZMod p)-(m0 : ZMod p))*(n : ZMod p) = (k : ZMod p)*(u : ZMod p) := by
      simpa only [Int.cast_sub, Int.cast_mul] using congrArg (fun a : ℤ => (a : ZMod p)) hZ
    have hf' : (m : ZMod p)-(m0 : ZMod p) = scale*(u : ZMod p) := by
      dsimp only [scale]
      rwa [div_mul_eq_mul_div, eq_div_iff hnF]
    unfold Prime019.affine
    linear_combination hf'
  refine ⟨(m0 : ZMod p),scale,hscale,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    have hQ : (m : ℚ) ∈ Reflection019.asRational M :=
      mem_image_of_mem (fun n : ℤ => (n : ℚ)) hm
    rw [hShape] at hQ
    obtain ⟨q,hq,he⟩ := mem_image.mp hQ
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨(u : ZMod p),mem_image_of_mem _ hu,(modLabel u m he.symm).symm⟩
  · intro hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    obtain ⟨m,hm,hmq⟩ := liftLabel u hu
    exact mem_image.mpr ⟨m,hm,modLabel u m hmq⟩

theorem modular_type {p : ℕ} [Fact p.Prime] (hp : 27 < p) {M : Finset ℤ}
    (hc : M.card = 5) (hf : Reflection019.ProgressionFree M)
    (hs : (Reflection019.reflections M).card ≤ 21) (hspan : ∀ m ∈ M, 0 ≤ m ∧ m ≤ 27) :
    ∃ b ∈ Reflection019.fiveCatalogue,
      Prime019.HasAffineShape (M.image (fun m : ℤ => (m : ZMod p)))
        (b.toFinset.image (fun n : ℤ => (n : ZMod p))) := by
  obtain ⟨b,hb,hshape⟩ := integer_type hc hf hs
  exact ⟨b,hb,reduce_shape hp hb hspan hshape⟩

#print axioms Reflection019.five_rigid
#print axioms integer_type
#print axioms modular_type

end CatalogueBridge
