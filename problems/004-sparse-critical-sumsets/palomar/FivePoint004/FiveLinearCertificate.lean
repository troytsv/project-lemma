module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FivePoint.LinearCertificate

structure Row where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr, Inhabited

def zero : Row := ⟨0, 0, 0⟩

def add (r s : Row) : Row := ⟨r.a+s.a, r.b+s.b, r.c+s.c⟩

def sub (r s : Row) : Row := ⟨r.a-s.a, r.b-s.b, r.c-s.c⟩

def smul (k : Int) (r : Row) : Row := ⟨k*r.a, k*r.b, k*r.c⟩

def eval {p : Nat} (r : Row) (x y : ZMod p) : ZMod p :=
  (r.a : ZMod p) + (r.b : ZMod p) * x + (r.c : ZMod p) * y

def combine : List Int → List Row → Row
  | k :: ks, r :: rs => add (smul k r) (combine ks rs)
  | _, _ => zero

theorem eval_add {p : Nat} (r s : Row) (x y : ZMod p) :
    eval (add r s) x y = eval r x y + eval s x y := by
  simp only [eval, add, Int.cast_add]
  ring

theorem eval_sub {p : Nat} (r s : Row) (x y : ZMod p) :
    eval (sub r s) x y = eval r x y - eval s x y := by
  simp only [eval, sub, Int.cast_sub]
  ring

private theorem eval_smul {p : Nat} (k : Int) (r : Row) (x y : ZMod p) :
    eval (smul k r) x y = (k : ZMod p) * eval r x y := by
  simp only [eval, smul, Int.cast_mul]
  ring

private theorem eval_combine {p : Nat} (x y : ZMod p) (coeff : List Int)
    (rows : List Row) (hzero : ∀ r ∈ rows, eval r x y = 0) :
    eval (combine coeff rows) x y = 0 := by
  induction coeff generalizing rows with
  | nil => simp [combine, eval, zero]
  | cons k ks ih =>
    cases rows with
    | nil => simp [combine, eval, zero]
    | cons r rs =>
      rw [combine, eval_add, eval_smul, hzero r (by simp)]
      rw [ih rs (fun s hs => hzero s (List.mem_cons_of_mem r hs))]
      simp

inductive Cert where
  | clash (negIndex : Nat) (factor : Int) (coeffs : List Int)
  | fork (indices : List Nat) (children : List Cert)

def goodFactor (factor : Int) : Bool :=
  decide (0 < factor.natAbs) && Nat.factorial 28 ^ 3 % factor.natAbs == 0

theorem goodFactor_cast_ne_zero {p : Nat} [Fact p.Prime] (hp : 29 ≤ p)
    {factor : Int} (hg : goodFactor factor = true) : (factor : ZMod p) ≠ 0 := by
  intro hzero
  have hint := (ZMod.intCast_zmod_eq_zero_iff_dvd factor p).mp hzero
  have habs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hint)
  have hdvd : factor.natAbs ∣ Nat.factorial 28 ^ 3 := by
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hg).2)
  have prime : p.Prime := Fact.out
  have factBound (n : Nat) (hn : n < p) : ¬p ∣ Nat.factorial n := by
    induction n with
    | zero => simpa using prime.ne_one
    | succ n ih =>
      rw [Nat.factorial_succ, prime.dvd_mul]
      exact fun h => h.elim
        (fun h => (Nat.not_le_of_lt hn) (Nat.le_of_dvd (Nat.succ_pos n) h))
        (ih (by omega))
  exact factBound 28 (by omega) (prime.dvd_of_dvd_pow (habs.trans hdvd))

def pairs : List (Nat × Nat) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11),
   (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11),
   (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11),
   (3,4), (3,5), (3,6), (3,7), (3,8), (3,9), (3,10), (3,11),
   (4,5), (4,6), (4,7), (4,8), (4,9), (4,10), (4,11),
   (5,6), (5,7), (5,8), (5,9), (5,10), (5,11),
   (6,7), (6,8), (6,9), (6,10), (6,11),
   (7,8), (7,9), (7,10), (7,11),
   (8,9), (8,10), (8,11),
   (9,10), (9,11),
   (10,11)]

private theorem ordered_pair_mem :
    ∀ i j : Fin 12, i < j → (i.val, j.val) ∈ pairs := by decide +kernel

def valid : Nat → List Row → List Row → List Row → Cert → Bool
  | 0, _, _, _, _ => false
  | _+1, neg, _, pos, .clash i k coeff =>
      decide (i < neg.length) && goodFactor k && coeff.length == pos.length &&
        decide (combine coeff pos = smul k neg[i]!)
  | fuel+1, neg, out, pos, .fork indices children =>
      indices.length == 12 &&
      indices.all (fun i => decide (i < out.length)) &&
      children.length == 66 &&
      (pairs.zip children).all (fun ((i, j), child) =>
        valid fuel neg out (sub out[indices[i]!]! out[indices[j]!]! :: pos) child)

theorem sound {p : Nat} [Fact p.Prime] (hp : 29 ≤ p) (x y : ZMod p)
    (S : Finset (ZMod p)) (neg out : List Row) (fuel : Nat) (pos : List Row)
    (cert : Cert) (hneg : ∀ r ∈ neg, eval r x y ≠ 0) (hout : ∀ r ∈ out, eval r x y ∈ S)
    (hpos : ∀ r ∈ pos, eval r x y = 0) (hvalid : valid fuel neg out pos cert = true) :
    12 ≤ S.card := by
  induction fuel generalizing pos cert with
  | zero => simp [valid] at hvalid
  | succ fuel ih =>
    cases cert with
    | clash i k coeff =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hvalid
      obtain ⟨hi, hk, _, hcomb⟩ := hvalid
      have heval := eval_combine x y coeff pos hpos
      rw [hcomb, eval_smul] at heval
      have hr : neg[i]! ∈ neg := by
        rw [getElem!_pos neg i hi]
        exact List.getElem_mem hi
      exact ((mul_ne_zero (goodFactor_cast_ne_zero hp hk) (hneg _ hr)) heval).elim
    | fork indices children =>
      simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
        and_assoc] at hvalid
      obtain ⟨hlen, hindex, hchildren, hchild⟩ := hvalid
      let output (i : Fin 12) := eval out[indices[i.val]!]! x y
      have hout' (i : Fin 12) : output i ∈ S := by
        have hi : i.val < indices.length := by simpa only [hlen] using i.isLt
        have hm : indices[i.val]! ∈ indices := by
          rw [getElem!_pos indices i.val hi]
          exact List.getElem_mem hi
        change eval out[indices[i.val]!]! x y ∈ S
        rw [getElem!_pos out indices[i.val]! (hindex _ hm)]
        exact hout _ (List.getElem_mem _)
      by_contra hn
      have hcollide : ∀ (i j : Fin 12), i < j → output i ≠ output j := by
        intro i j hij heq
        obtain ⟨k, hk, hpair⟩ := List.mem_iff_getElem.mp (ordered_pair_mem i j hij)
        have hzip : k < (pairs.zip children).length := by
          simpa [List.length_zip, hchildren, pairs] using hk
        have hmem : ((i.val, j.val), children[k]'(by simpa [hchildren, pairs] using hk)) ∈
            pairs.zip children := by
          apply List.mem_iff_getElem.mpr
          exact ⟨k, hzip, by rw [List.getElem_zip, hpair]⟩
        have hnext := hchild _ hmem
        have hzero : eval (sub out[indices[i.val]!]! out[indices[j.val]!]!) x y = 0 := by
          rw [eval_sub]
          exact sub_eq_zero.mpr heq
        apply hn (ih _ _ ?_ hnext)
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hzero
        · exact hpos r hr
      apply hn
      have hb := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) output
        (fun i _ => hout' i)
        (by
          intro i _ j _ heq
          rcases lt_trichotomy i j with hij | hij | hji
          · exact (hcollide i j hij heq).elim
          · exact hij
          · exact (hcollide j i hji heq.symm).elim)
      simpa using hb

end FivePoint.LinearCertificate
