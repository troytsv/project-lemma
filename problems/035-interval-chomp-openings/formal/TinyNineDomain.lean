import TinyNineNarrow
import TinyFiveDomainCheck
open Interval.Rotor (Form Fits Matrix span norm stage digit step dfa cap clipped Cropped stage_right stage_next stage_lt norm_end stage_end stage_zero stage_wrap norm_zero stage_tail)
open Interval.Rotor.Domain (low age get_age get_low matchRow low_le nextMin tick next_good
  allBelow atIndex countAt summary pointer matched ready)

namespace Interval.Crank.Domain
variable {F : Form} {a k i : Nat} {H : Nat → Nat}
def allowed (F : Form) (k j h z : Nat) : Bool :=
  decide (h ≤ digit z (j+F.c-span F) + 1 ∧
          ((h = 0 → digit z F.c ≠ F.c) ∧ live (span F) (k+h) j) ∧
          (k = F.last → j+F.delay = span F+1 → digit z 0 = 0))

theorem allowed_good (ha : Fits F a) (hc : F.c=9) (ok : Good F a k H)
    (hi : i < a) {z d : Nat}
    (present : matchRow F z (age F H k i) d (fun l => low H k l i)) :
    allowed F k (stage F a i) (H i-k) z = true := by
  have := F.left
  have := F.right
  have := F.lower
  have := F.delayBound
  have := F.delayPos
  obtain ⟨u,_,m⟩ := present
  have b := ok.2.2.1 i hi
  have topo := stage_lt ha hi
  unfold allowed
  apply decide_eq_true
  refine ⟨?_,?_,?_⟩
  · rw [m _ (by omega)]
    dsimp only
    by_cases h : low H k (stage F a i+F.c-span F) i < 3
    · obtain ⟨x,xl,hx,e⟩ := get_low h
      have span : i+F.c ≤ a+x := by
        unfold Fits at ha
        unfold stage span at xl
        (repeat' split at xl) <;> omega
      have := (ok.2.2.2.2.2 x i hx hi).1 span
      omega
    · omega
  · constructor
    · intro zero eq
      obtain ⟨x,hx,dist,e⟩ := get_age (F:=F) (H:=H) (k:=k) (i:=i) (by omega)
      have := (ok.2.2.2.2.2 x i hx hi).2 (by omega)
      omega
    · rw [stage_live ha hc hi,show k+(H i-k) = H i by omega]
      exact ok.2.2.2.1 i hi
  · intro ten j
    obtain ⟨x,_,eq,early⟩ := ok.2.2.2.2.1
    have bound := early ten
    have := stage_right ha hi F.delayBound
    have := stage_right ha hi (w:=F.delay-1) (by omega)
    rw [m 0 (by omega)]
    dsimp only
    have := low_le (H:=H) (k:=k) (x:=x) (i:=i) (by omega) (Nat.zero_le x)
    omega

def edge (F : Form) (k : Nat) (B D : Matrix) (j r h : Nat) : Bool :=
  let z := summary F D j r
  let d := step B j (digit z (F.c+1)) h
  if allowed F k j h z then
    if j+1 = span F then (if min (digit z 0) h = 0 then d == 1 else true)
    else ready F D (j+1) (pointer F D j r h) (tick F (digit z F.c) h) d (nextMin z j h)
  else true

end Interval.Crank.Domain

namespace Interval.Crank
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

theorem next_edge (ha : Fits F a) (hc : F.c=9) (ok : Good F a k H)
    (checked : DomainCheck F k start B D = true) {r : Nat} (hi : i < a)
    (seenNow : seen F D (stage F a i) r H k i (eval (dfa F B a) k H i start)) :
    let z := summary F D (stage F a i) r
    let h := H i-k
    let d := eval (dfa F B a) k H (i+1) start
    if stage F a i+1 = span F then (if min (digit z 0) h = 0 then d == 1 else true) = true
    else ready F D (stage F a i+1) (pointer F D (stage F a i) r h)
      (tick F (digit z F.c) h) d (nextMin z (stage F a i) h) = true := by
  have b := ok.2.2.1 i hi
  have eq := allowed_good ha hc ok hi seenNow.2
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

theorem scan (ha : Fits F a) (hc : F.c=9) (ok : Good F a k H)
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
    have e := next_edge ha hc ok checked lt s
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
    (ha : Fits F a) (hc : F.c=9) (ok : Good F a k H)
    (checked : DomainCheck F k start B D = true) :
    eval (dfa F B a) k H a start = 1 := by
  have := F.lower
  have := F.right
  have := ha.1
  have hi : a-1 < a := by omega
  obtain ⟨r,s⟩ := scan ha hc ok checked hi
  have e := next_edge ha hc ok checked hi s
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
end Interval.Crank


