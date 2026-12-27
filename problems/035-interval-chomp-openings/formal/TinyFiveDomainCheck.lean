import TinyFiveDomain

namespace Interval.Rotor.Domain
variable {F : Form}

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allBelow p n

theorem atIndex {p : Nat → Bool} {n i : Nat}
    (c : allBelow p n = true) (h : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at c
    by_cases eq : i = n
    · exact eq.symm ▸ c.1
    · exact ih c.2 (by omega)

/-- Positive row indices carry a prefix summary and four proof pointers.
    The repeat may be taken or skipped, with common prefix data. -/
def countAt (F : Form) (D : Matrix) (j : Nat) := digit (D (norm F j)) 0
def summary (F : Form) (D : Matrix) (j u : Nat) :=
  (D (norm F j) >>> (16*(F.c+6)*u)) &&& (2^(16*(F.c+2))-1)
def pointer (F : Form) (D : Matrix) (j u h : Nat) :=
  digit (D j) ((F.c+6)*u+F.c+2+h)

def agrees (F : Form) (z u d : Nat) (f : Nat → Nat) : Bool :=
  digit z F.c == u && digit z (F.c+1) == d && allBelow (fun l => digit z l == f l) F.c

theorem matched {z u d : Nat} {f : Nat → Nat} (ok : agrees F z u d f = true) :
    matchRow F z u d f := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1,ok.1.2,fun l hl => eq_of_beq (atIndex (p:=fun l => digit z l == f l) ok.2 hl)⟩

def ready (F : Form) (D : Matrix) (j r u d : Nat) (f : Nat → Nat) : Bool :=
  decide (0 < r ∧ r ≤ countAt F D j) && agrees F (summary F D j r) u d f

def edge (F : Form) (k : Nat) (B D : Matrix) (j r h : Nat) : Bool :=
  let z := summary F D j r
  let d := step B j (digit z (F.c+1)) h
  if allowed F k j h z then
    if j+1 = span F then (if min (digit z 0) h = 0 then d == 1 else true)
    else ready F D (j+1) (pointer F D j r h) (tick F (digit z F.c) h) d (nextMin z j h)
  else true

end Interval.Rotor.Domain

namespace Interval.Rotor
variable {F : Form}
open Domain

def DomainCheck (F : Form) (k start : Nat) (B D : Matrix) : Bool :=
  ready F D 0 1 0 start (fun _ => 3) &&
  allBelow (fun j => allBelow (fun r => allBelow (edge F k B D j (r+1)) 4) (countAt F D j)) (span F)

namespace Domain

variable {a i k start : Nat} {B D : Matrix} {H : Nat → Nat}

def seen (F : Form) (D : Matrix) (j r : Nat) (H : Nat → Nat) (k i d : Nat) : Prop :=
  (0 < r ∧ r ≤ countAt F D j) ∧
   matchRow F (summary F D j r) (age F H k i) d (fun l => low H k l i)

theorem next_edge (ha : Fits F a) (ok : Good F a k H)
    (checked : DomainCheck F k start B D = true) {r : Nat} (hi : i < a)
    (seenNow : seen F D (stage F a i) r H k i (eval (dfa F B a) k H i start)) :
    let z := summary F D (stage F a i) r
    let h := H i-k
    let d := eval (dfa F B a) k H (i+1) start
    if stage F a i+1 = span F then (if min (digit z 0) h = 0 then d == 1 else true) = true
    else ready F D (stage F a i+1) (pointer F D (stage F a i) r h)
      (tick F (digit z F.c) h) d (nextMin z (stage F a i) h) = true := by
  have b := ok.2.2.1 i hi
  have eq := allowed_good ha ok hi seenNow.2
  have h := (Bool.and_eq_true _ _).mp checked
  have ij := atIndex h.2 (stage_lt ha hi)
  have ir := atIndex ij (show r-1 < countAt F D (stage F a i) by
    have := seenNow.1
    omega)
  have e := atIndex ir (show H i-k < 4 by omega)
  rw [show r-1+1 = r by have := seenNow.1; omega] at e
  simp only [edge,eq,seenNow.2.2.1] at e
  dsimp only
  rw [eval]
  unfold dfa
  split <;> rename_i hfin
  · rw [ite_eq_left hfin] at e; exact e
  · rw [ite_eq_right hfin] at e; exact e

theorem scan (ha : Fits F a) (ok : Good F a k H)
    (checked : DomainCheck F k start B D = true) (hi : i < a) :
    ∃ r, seen F D (stage F a i) r H k i (eval (dfa F B a) k H i start) := by
  induction i with
  | zero =>
    have init := (Bool.and_eq_true _ _).mp checked
    have ready0 := init.1
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ready0
    rw [stage_zero ha]
    exact ⟨1,ready0.1,matched ready0.2⟩
  | succ i ih =>
    have lt : i < a := by omega
    obtain ⟨r,s⟩ := ih lt
    have e := next_edge ha ok checked lt s
    have ne : stage F a i+1 ≠ span F := by
      have := F.lower
      have := F.right
      have := stage_right ha lt (w:=1) (by omega)
      omega
    dsimp only at e
    rw [ite_eq_right ne] at e
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at e
    have m := matched e.2
    refine ⟨pointer F D (stage F a i) r (H i-k), ?_⟩
    unfold seen countAt summary
    rw [stage_next ha lt]
    refine ⟨e.1, ?_,m.2.1,?_⟩
    · rw [age,←s.2.1]
      exact m.1
    · intro l hl
      exact (m.2.2 l hl).trans (next_good ha lt s.2 hl)

end Domain

theorem domain_coverage {a k start : Nat} {H : Nat → Nat} {B D : Matrix}
    (ha : Fits F a) (ok : Good F a k H)
    (checked : DomainCheck F k start B D = true) :
    eval (dfa F B a) k H a start = 1 := by
  have := F.lower
  have := F.right
  have := ha.1
  have hi : a-1 < a := by omega
  obtain ⟨r,s⟩ := scan ha ok checked hi
  have e := next_edge ha ok checked hi s
  dsimp only at e
  have last : stage F a (a-1)+1 = span F := by
    rw [stage_tail ha (by omega)]
    unfold span
    omega
  rw [ite_eq_left last] at e
  have zero : min (digit (summary F D (stage F a (a-1)) r) 0) (H (a-1)-k) = 0 := by
    rw [s.2.2.2 0 (by omega)]
    dsimp only
    obtain ⟨x,hx,eq,_⟩ := ok.2.2.2.2.1
    by_cases lt : x < a-1
    · have := low_le (H:=H) (k:=k) lt (Nat.zero_le x)
      omega
    · have : x = a-1 := by omega
      subst x
      omega
  rw [ite_eq_left zero, show a-1+1 = a by omega] at e
  exact eq_of_beq e

#print axioms domain_coverage
end Interval.Rotor


