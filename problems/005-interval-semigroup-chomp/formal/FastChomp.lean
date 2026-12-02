import PhysicalSymbolic

namespace IntervalChomp.Periodic.Symbolic.Fast

private theorem mux (p lo hi : Bool) :
    ((true ^^ p) && lo || p && hi) = if p then hi else lo := by
  cases p <;> simp

def packedBdd (ones : Nat) (plane : Nat → Nat) : Bdd → Nat
  | .yes => ones
  | .no => 0
  | .test i lo hi =>
    let p := plane i
    if p = 0 then packedBdd ones plane lo
    else if p = ones then packedBdd ones plane hi
    else (((ones ^^^ p) &&& packedBdd ones plane lo) ||| (p &&& packedBdd ones plane hi))

theorem packedBdd_bit {ones j : Nat} (hj : ones.testBit j = true) (plane : Nat → Nat)
    (b : Bdd) : (packedBdd ones plane b).testBit j = b.eval (fun i => (plane i).testBit j) := by
  induction b with
  | yes => exact hj
  | no => simp [packedBdd,Bdd.eval]
  | test i lo hi hlo hhi =>
    simp only [packedBdd, Bdd.eval]
    by_cases h0 : plane i = 0
    · simp [h0,hlo]
    by_cases h1 : plane i = ones
    · have hn : ones ≠ 0 := h1 ▸ h0
      simp [h1,hn,hj,hhi]
    simp only [ite_eq_right h0,ite_eq_right h1,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,hlo,hhi,hj]
    apply mux

def packedActions (ones : Nat) (plane : Nat → Nat) : List Action → Nat
  | [] => 0
  | m :: ms =>
    let legal := packedBdd ones plane m.legal
    if legal = 0 then packedActions ones plane ms else
      let child := packedBdd ones (fun d => (m.remap d).elim (fun b => if b then ones else 0) plane)
        m.childLosing
      (legal &&& child) ||| packedActions ones plane ms

theorem packedActions_bit {ones j : Nat} (hj : ones.testBit j = true) (plane : Nat → Nat)
    (ms : List Action) : (packedActions ones plane ms).testBit j = ms.any (fun m =>
      m.legal.eval (fun d => (plane d).testBit j) &&
      m.childLosing.eval (fun d => (m.remap d).elim id (fun i => (plane i).testBit j))) := by
  induction ms with
  | nil => simp [packedActions]
  | cons m ms ih =>
    simp only [packedActions, List.any_cons]
    by_cases h : packedBdd ones plane m.legal = 0
    · have hf : m.legal.eval (fun d => (plane d).testBit j) = false := by
        simpa [h] using (packedBdd_bit hj plane m.legal).symm
      simp [h,hf,ih]
    simp only [ite_eq_right h,Nat.testBit_or,Nat.testBit_and,packedBdd_bit hj,ih]
    congr 3
    funext d
    cases m.remap d with
    | inl b => cases b <;> simp [hj]
    | inr i => simp

def checkBits (ones : Nat) (plane : Nat → Nat) (a k g x : Nat) (profile : Nat → Bdd) : Bool :=
  packedBdd ones plane (profile x) == (ones ^^^ packedActions ones plane (compiledActions a k g x profile))

theorem checkBits_spec {ones j a k g x : Nat} {plane : Nat → Nat} {profile : Nat → Bdd}
    {C : Set Nat} (ha : 0 < a) (hC : LegalSuffix a k x C)
    (hj : ones.testBit j = true) (he : ∀ d, (plane d).testBit j = assignment C d)
    (ok : checkBits ones plane a k g x profile = true) :
    (profile x).eval (assignment C) = true ↔
      ¬ ∃ y ∈ board a k x C, x ≤ y+g ∧ y ≤ x+g ∧
        (profile (min x y)).eval (assignment (suffix a k x y C)) = true := by
  have ht := congrArg (fun n : Nat => n.testBit j) (of_decide_eq_true (p :=
    packedBdd ones plane (profile x) = (ones ^^^ packedActions ones plane (compiledActions a k g x profile)))
    (by simpa [checkBits] using ok))
  rw [packedBdd_bit hj, Nat.testBit_xor, packedActions_bit hj, hj] at ht
  have hfun : (fun d => (plane d).testBit j) = assignment C := funext he
  rw [hfun] at ht
  rw [ht, ← compiled_actions_spec ha hC]
  cases (compiledActions a k g x profile).any _ <;> decide

end IntervalChomp.Periodic.Symbolic.Fast
