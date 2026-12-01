import Basics
import Mathlib.Tactic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic

namespace SparseCritical

private def cell {p : ℕ} [NeZero p] (x : ZMod p) : Fin 6 :=
  ⟨6*x.val / p, (Nat.div_lt_iff_lt_mul (NeZero.pos p)).2 (by
    have h := x.val_lt
    omega)⟩

private theorem near {p : ℕ} [NeZero p] {x y : ZMod p} (h : cell x = cell y) :
    -(p : ℤ) < 6*((x.val : ℤ)-y.val) ∧ 6*((x.val : ℤ)-y.val) < p := by
  have he : 6*x.val / p = 6*y.val / p := congrArg Fin.val h
  have hx := Nat.mod_add_div (6*x.val) p
  have hy := Nat.mod_add_div (6*y.val) p
  rw [he] at hx
  have hx' := Nat.mod_lt (6*x.val) (NeZero.pos p)
  have hy' := Nat.mod_lt (6*y.val) (NeZero.pos p)
  omega

private theorem smallLifts {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) (o : ZMod p)
    (ho : o ∈ B) (hsize : 6^(B.card-1) < p) :
    ∃ (r : ZMod p) (f : ZMod p → ℤ), r ≠ 0 ∧
      (∀ b, (f b : ZMod p) = r*(b-o)) ∧
      ∀ b ∈ B, -(p : ℤ) < 6*f b ∧ 6*f b < p := by
  classical
  let T := B.erase o
  let box (t : ZMod p) (b : T) := cell (t*(b.val-o))
  have hcard : Fintype.card (T → Fin 6) < Fintype.card (ZMod p) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    simpa only [T, Finset.card_erase_of_mem ho] using hsize
  obtain ⟨u,v,huv,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  let f (b : ZMod p) := ((u*(b-o)).val : ℤ) - (v*(b-o)).val
  refine ⟨u-v, f, sub_ne_zero.mpr huv, ?_, ?_⟩
  · intro b
    simp [f, sub_mul]
  · intro b hb
    by_cases beq : b = o
    · subst b
      have hp := NeZero.pos p
      simp [f, hp]
    · exact near (congrFun hbox ⟨b, Finset.mem_erase.mpr ⟨beq,hb⟩⟩)

private theorem eq_of_close {p : ℕ} {i j : ℤ}
    (h : (i : ZMod p) = j) (lo : -(p:ℤ) < j-i) (hi : j-i < p) : i=j := by
  obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i j p).mp h
  by_cases h0 : q = 0
  · subst q
    omega
  · rcases lt_or_gt_of_ne h0 with hq' | hq'
    · have h1 : q ≤ -1 := by omega
      nlinarith [mul_nonneg (show (0:ℤ) ≤ p by positivity) (show 0 ≤ -1-q by omega)]
    · have h1 : 1 ≤ q := by omega
      nlinarith [mul_nonneg (show (0:ℤ) ≤ p by positivity) (show 0 ≤ q-1 by omega)]

/-- A small set can be lifted together with all its reflections at no cardinality cost. -/
theorem lift_reflections {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) (hne : B.Nonempty)
    (hs : 6^(B.card-1) < p) (hap : APFree B) :
    ∃ X : Finset ℤ, X.card = B.card ∧ APFree X ∧
      (fullReflections X).card ≤ (fullReflections B).card := by
  classical
  obtain ⟨o,ho⟩ := hne
  obtain ⟨r,f,hr,hcast,hnear⟩ := smallLifts B o ho hs
  let X := B.image f
  have inj : Function.Injective f := by
    intro x y h
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) h
    rw [hcast,hcast] at hh
    exact sub_left_inj.mp (mul_left_cancel₀ hr hh)
  refine ⟨X, Finset.card_image_of_injective _ inj, ?_, ?_⟩
  · intro a ha b hb c hc he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
    have he' := congrArg (fun z : ℤ => (z : ZMod p)) he
    simp only [Int.cast_add, hcast] at he'
    have hh : r*(i+k-(j+j))=0 := by linear_combination he'
    exact congrArg f (hap i hi j hj k hk (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hr)))
  · have width (s : ℤ) (h : s ∈ fullReflections X) :
        -(p:ℤ) < 2*s ∧ 2*s < p := by
      obtain ⟨b,hb,ht⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨_,hi'⟩ := hnear i hi
      obtain ⟨hj',_⟩ := hnear j hj
      have hi'' := (hnear i hi).1
      have hj'' := (hnear j hj).2
      constructor <;> omega
    let cast (z : ℤ) := (z : ZMod p)
    have hInj : Set.InjOn cast (fullReflections X : Set ℤ) := by
      intro i hi j hj hh
      obtain ⟨il,iu⟩ := width i hi
      obtain ⟨jl,ju⟩ := width j hj
      exact eq_of_close hh (by omega) (by omega)
    have hsub : (fullReflections X).image cast ⊆ (fullReflections B).image (fun z => r*(z-o)) := by
      intro s h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨b,hb,ht⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
      refine Finset.mem_image.mpr ⟨i+i-j, Finset.mem_biUnion.mpr
        ⟨i,hi,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩, ?_⟩
      simp only [cast, Int.cast_sub, Int.cast_add, hcast]
      ring
    calc
      _ = ((fullReflections X).image cast).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le

end SparseCritical
