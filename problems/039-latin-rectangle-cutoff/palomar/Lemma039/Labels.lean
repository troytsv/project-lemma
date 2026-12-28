module

public import Lemma039.ClassLines

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {m p : ℕ} {E : Type*}

/-- Ordered label pairs include the true diagonal. Exclude it explicitly in theorems. -/
def symbols (E : Type*) [Fintype E] (T : Finset (ZMod p)) := (univ : Finset E) ×ˢ T
def rows (m : ℕ) [NeZero m] (T : Finset (ZMod p)) := L m ×ˢ T

theorem symbol_count [Fintype E] (T : Finset (ZMod p)) :
    (symbols E T).card = Fintype.card E * T.card := by
  rw [symbols,card_product,card_univ]

theorem row_count (m : ℕ) [NeZero m] (T : Finset (ZMod p)) :
    (rows m T).card = B m * T.card := by
  rw [rows,card_product,card_L]

variable [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {x y : ZMod p}

theorem Transversal.real_card (hT : Transversal T) : 2 * (T.card : ℝ) = width p := by
  rw [width_nat]
  exact_mod_cast hT.card

theorem Transversal.positive (hT : Transversal T) : 0 < T.card := by
  have := hT.card
  have := (Fact.out : p.Prime).one_lt
  omega

theorem Transversal.symbol_count [Fintype E] (hT : Transversal T) :
    2 * ((symbols E T).card : ℝ) = (Fintype.card E : ℝ) * width p := by
  rw [LatinPhase.symbol_count,Nat.cast_mul,← hT.real_card]
  ring

theorem Transversal.row_count (m : ℕ) [NeZero m] (hT : Transversal T) :
    2 * ((rows m T).card : ℝ) = (B m:ℝ) * width p := by
  rw [LatinPhase.row_count,Nat.cast_mul,← hT.real_card]
  ring

def rowDataMean (m : ℕ) [NeZero m] (T : Finset (ZMod p)) (f : H m × ZMod p → ℝ) :=
  (∑ q ∈ rows m T, f q) / (rows m T).card

def symmetricData (D : H m → ZMod p → ZMod p → ℝ) : Prop :=
  ∀ b ∈ L m, ∀ s t, D (-b) (-s) (-t) = D b s t

/-- The sign replacement is valid after summing over the primitive rows. -/
theorem physical_to_line (hT : Transversal T) (hx : x ∈ T) (y : ZMod p)
    (D : H m → ZMod p → ZMod p → ℝ) (hD : symmetricData D) :
    rowDataMean m T (fun q => D q.1 (q.2*x) (q.2*y)) =
      rowMean m (fun b => lineMean (y/x) (D b)) := by
  have hx0 := hT.ne_zero hx
  let g (j : ZMod p) := ∑ b ∈ L m, D b (j*x) (j*y)
  have he (j : ZMod p) : g (-j) = g j := by
    unfold g
    rw [← sum_L_neg (fun b => D b (-j*x) (-j*y)), neg_mul,neg_mul]
    exact sum_congr rfl fun b hb => hD b hb _ _
  have hl (b : H m) :
      ∑ j ∈ LatinPhase.star p, D b (j*x) (j*y) = lineSum (y/x) (D b) := by
    rw [lineSum, ← sum_star_mul hx0 (fun s => D b s (y/x*s))]
    refine sum_congr rfl fun j _ => ?_
    rw [show y/x*(j*x) = j*y by field_simp]
  have hs : 2 * (∑ q ∈ rows m T, D q.1 (q.2*x) (q.2*y)) =
      ∑ b ∈ L m, lineSum (y/x) (D b) := by
    rw [rows, sum_product,sum_comm,hT.sum_even g he]
    unfold g
    rw [sum_comm]
    exact sum_congr rfl fun b _ => hl b
  unfold rowDataMean rowMean lineMean
  rw [show (∑ b ∈ L m, lineSum (y/x) (D b) / width p) =
      (∑ b ∈ L m, lineSum (y/x) (D b)) / width p by simp only [div_eq_mul_inv, sum_mul],
    ← hs, ← hT.real_card,row_count,Nat.cast_mul]
  have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.positive.ne'
  have hb : (B m : ℝ) ≠ 0 := by exact_mod_cast (B_pos (NeZero.pos m)).ne'
  exact (show ∀ z : ℝ, z / ((B m : ℝ) * T.card) = 2*z/(2*T.card)/B m from
    fun z => by field_simp) _

theorem neg_score (b a : H m) (s : ZMod p) :
    score (theta (-b) a) (-s) = score (theta b a) s := by
  rw [score,score,← ((arg_neg s).add (theta_neg_left b a)).folded_eq,
    ← neg_add,folded_neg]

theorem raw_symmetric (p : ℕ) [Fact p.Prime] (a c : H m) :
    symmetricData (p := p) (fun b => raw (theta b a) (theta b c)) := by
  intro b _ s t
  simp only [raw,neg_score]

def basicScore (q : H m × ZMod p) (u : H m × ZMod p) :=
  score (theta q.1 u.1) (q.2*u.2)

def basicMean (T : Finset (ZMod p)) (u v : H m × ZMod p) :=
  rowDataMean m T (fun q => |basicScore q u - basicScore q v|)

theorem basic_line (hT : Transversal T) (hx : x ∈ T) (a c : H m) (y : ZMod p) :
    basicMean T (a,x) (c,y) = rawLine (y/x) a c :=
  physical_to_line (m := m) hT hx y _ (raw_symmetric p a c)

theorem distinct_scores (hp : 5 ≤ p) (hT : Transversal T)
    (hu : p.Coprime m) {u v : H m × ZMod p}
    (huT : u ∈ symbols (H m) T) (hvT : v ∈ symbols (H m) T) (hne : u ≠ v) :
    basicMean T u v - rawSquare p u.1 v.1 =
      (p+1:ℝ) / (p * width p) * indicator u.1 v.1 := by
  obtain ⟨a,x⟩ := u
  obtain ⟨c,y⟩ := v
  have hx := (mem_product.mp huT).2
  have hy := (mem_product.mp hvT).2
  have hyx : y / x ≠ -1 := by
    intro h
    have he : y = -x := by simpa only [neg_one_mul] using (div_eq_iff (hT.ne_zero hx)).mp h
    exact hT.neg_notMem hx (he ▸ hy)
  rw [basic_line hT hx]
  apply coprime_class_exact hp hu (div_ne_zero (hT.ne_zero hy) (hT.ne_zero hx)) hyx
  intro h1 he
  have hh : y = x := (div_eq_one_iff_eq (hT.ne_zero hx)).mp h1
  exact hne (Prod.ext he hh.symm)

end LatinPhase
end
