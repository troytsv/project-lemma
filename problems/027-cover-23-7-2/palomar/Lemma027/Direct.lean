module

public import Lemma027.Choice

@[expose] public section

namespace SmallSeven.Machine

def code (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => code f k ||| ((f k).toNat <<< k)

theorem codeBit (f : Nat → Bool) (n j : Nat) :
    (code f n).testBit j = (decide (j<n) && f j) := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code,Nat.testBit_or,ih,Nat.testBit_shiftLeft,Nat.testBit_bool_toNat]
    by_cases a : j < n
    · simp [a,show j < n+1 by omega,show ¬j ≥ n by omega]
    by_cases b : j = n
    · simp [b]
    simp [a,show ¬j < n+1 by omega,show j-n ≠ 0 by omega]

theorem codeSmall (f : Nat → Bool) : code f 15 < 32768 := by
  apply Nat.lt_pow_two_of_testBit (n:=15)
  intro j hj; rw [codeBit]; simp [Nat.not_lt_of_ge hj]

abbrev Table := Nat → Nat → Bool
def val (A : Table) (i j : Nat) := (A i j).toNat
def overlaps (A : Table) (x y b : Nat) :=
  total (fun j => val A x j * val A y j) b

structure Incidence (A : Table) (v b : Nat) : Prop where
  cap : ∀ j < b, total (fun i => val A i j) v ≤ 7
  pair : ∀ x < v, ∀ y < v, x ≠ y → ∃ j < b, A x j = true ∧ A y j = true

theorem overlapSelf (A : Table) (x b : Nat) : overlaps A x x b = total (val A x) b := by
  apply tExt; intro j _; unfold val
  cases A x j <;> rfl

theorem overlapPos {A v b} (a : Incidence A v b) {x y} (hx : x < v) (hy : y < v)
    (ne : x ≠ y) : 1 ≤ overlaps A x y b := by
  obtain ⟨j,hj,p,q⟩ := a.pair x hx y hy ne
  have h := t_extra (f := fun i => val A x i * val A y i) (Nat.le_refl _) hj
  have u : val A x j * val A y j = 1 := by simp [val,p,q]
  rw [u] at h
  exact Nat.le_trans (Nat.le_add_left _ _) h

theorem fourNeeded {A v b} (a : Incidence A v b) (big : 22 ≤ v)
    {x} (hx : x < v) : 4 ≤ total (val A x) b := by
  have le : total (fun i => 1 + if i = x then total (val A x) b else 0) v ≤
      total (fun i => overlaps A x i b + if i = x then 1 else 0) v := by
    apply tLE; intro i hi
    by_cases h : i = x
    · subst i; simp [overlapSelf,Nat.add_comm]
    simpa [h] using overlapPos a hx hi (Ne.symm h)
  have bound : total (fun i => overlaps A x i b) v ≤ total (val A x) b * 7 := by
    unfold overlaps
    rw [tCross (fun i j => val A x j * val A i j),← tRight]
    apply tLE;intro j hj
    rw [tLeft]; exact Nat.mul_le_mul_left _ (a.cap j hj)
  simp only [tAdd,tSelf,spike,hx,↓reduceIte] at le
  omega

theorem needThirteen {A b} (a : Incidence A 22 b) : 13 ≤ b := by
  have xl : total (fun _ => 4) 22 ≤ total (fun i => total (val A i) b) 22 :=
    tLE (fun _ hx => fourNeeded a (by decide) hx)
  have xh : total (fun j => total (fun i => val A i j) 22) b ≤ total (fun _ => 7) b := tLE a.cap
  rw [tSelf,tCross (val A)] at xl
  rw [tSelf] at xh
  omega

theorem codeMatches (A : Table) (i : Nat) {j} (hj : j < 15) :
    bit (code (A i) 15) j = val A i j := by simp [bit,codeBit,hj,val]

theorem compiled {A} (a : Incidence A 23 15)
    (full : ∀ j < 15, total (fun i => val A i j) 23 = 7) : Good (fun i => code (A i) 15) := by
  refine ⟨fun i _ => codeSmall _,?_,?_,?_⟩
  · intro i hi
    unfold count
    rw [tExt (@codeMatches A i)]
    exact fourNeeded a (by decide) hi
  · intro i hi k hk
    have e : meet (code (A i) 15) (code (A k) 15) = overlaps A i k 15 := by
      apply tExt; intro j hj; rw [bit_prod,codeMatches A i hj,codeMatches A k hj]
    rw [e]
    by_cases h : i = k
    · subst k; rw [overlapSelf]
      exact Nat.le_trans (by decide : 1 ≤ 4) (fourNeeded a (by decide) hi)
    exact overlapPos a hi hk h
  intro j hj
  rw [← full j hj]
  exact tExt (fun i _ => codeMatches A i hj)

end SmallSeven.Machine
