import MiddlePassScreen
namespace MiddlePass.Table
open Interval Rim Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


inductive Name
  | n1 | n16 | n19 | n21 | n22 | n28 | n49 | n51 | n53 | n83 | n115
  deriving DecidableEq, Repr

structure Marks where
  z : Bool
  y : Bool
  x : Bool
  o : Bool
  p : Bool
  j : Bool
  k : Bool
  deriving DecidableEq

structure EndBits where
  l : Bool
  h : Bool
  u : Bool
  v : Bool
  deriving DecidableEq

open Name

def flags : Name → Marks
  | n1   => ⟨true, false,false,false,false,false,false⟩
  | n16  => ⟨false,false,false,false,true, false,false⟩
  | n19  => ⟨true, true, false,false,true, false,false⟩
  | n21  => ⟨true, false,true, false,true, false,false⟩
  | n22  => ⟨false,true, true, false,true, false,false⟩
  | n28  => ⟨false,false,true, true, true, false,false⟩
  | n49  => ⟨true, false,false,false,true, true, false⟩
  | n51  => ⟨true, true, false,false,true, true, false⟩
  | n53  => ⟨true, false,true, false,true, true, false⟩
  | n83  => ⟨true, true, false,false,true, false,true⟩
  | n115 => ⟨true, true, false,false,true, true, true⟩

def rule (n : Name) (w : EndBits) : Bool :=
  match n with
  | n1 => true
  | n49 => (w.l == !w.u) && w.h || (!w.l && !w.h && !w.u)
  | n51 | n53 => w.l && w.h && w.u
  | n83 => w.l && w.h
  | n115 => w.l && !w.h && (w.u == w.v)
  | _ => w.l && !w.h

def fits (n : Name) (w : EndBits) : Bool :=
  let f := flags n
  (f.j || (!w.u && !w.v)) && (f.k || !w.v) && (f.p || (!w.l && !w.h))

open Classical in
def marks (a c : Nat) (P : Board) : Marks :=
  ⟨decide (P (3*a-3)),decide (P (3*a-2)),decide (P (3*a-1)),decide (P (3*a)),
    decide (P (3*a+(c-2))),decide (P (4*a-3)),decide (P (4*a-2))⟩

open Classical in
def tail (a : Nat) (P : Board) : EndBits :=
  ⟨decide (pop P (4*a) (5*a-4)%2=1),decide (P (5*a-4)),decide (P (5*a-3)),
    decide (P (5*a-2))⟩

variable {n : Name}

structure State (a c : Nat) (n : Name) (P : Board) extends Frame a c P where
  prefixC : ∀ z, a≤z → z<3*a-3 → P z
  prefixD : ∀ z, 3*a<z → z<4*a-3 → z≠3*a+(c-2) → P z
  skip : ¬P (4*a-1)
  roof : ∀ z, P z → z≤5*a-2
  matchUp : marks a c P=flags n

theorem State.pin (v : State a c n P) :
    (P (3*a-3) ↔ (flags n).z) ∧ (P (3*a-2) ↔ (flags n).y) ∧
    (P (3*a-1) ↔ (flags n).x) ∧ (P (3*a) ↔ (flags n).o) ∧
    (P (3*a+(c-2)) ↔ (flags n).p) ∧ (P (4*a-3) ↔ (flags n).j) ∧
    (P (4*a-2) ↔ (flags n).k) := by
  rw [←v.matchUp]
  simp [marks]

theorem State.noP (s : Size a c) (v : State a c n P)
    (d : ¬P (3*a+(c-2))) (g : 4*a≤x) : ¬P x := by
  intro p
  have := v.roof _ p; have := s.width;have := s.offset
  by_cases j : x<4*a+(c-2)
  · have t := v.field.2.2 _ p (3*a) (.inr (by omega)) (by unfold D;omega)
    have := (v.pin.2.2.2.1).mp t
    have u : (flags n).p := by cases n <;> simp_all only [flags,Bool.false_eq_true]
    exact d ((v.pin.2.2.2.2.1).mpr u)
  exact d (v.field.2.2 _ p _ (.inr (by omega)) (by unfold D;omega))

theorem State.fits (s : Size a c) (v : State a c n P) : fits n (tail a P) := by
  have := s.width;have := s.offset
  have j := v.pin.2.2.2.2.2.1
  have k' := v.pin.2.2.2.2.2.2
  have d := v.pin.2.2.2.2.1
  have e : ¬(flags n).p → pop P (4*a) (5*a-4)=0 := fun t =>
    pop0 (fun _ i _ => v.noP s (mt d.mp t) i)
  have b : ∀ w : Bool, w ∨ ¬w := fun w => Classical.em _
  have lift : ∀ {x y}, P y → 4*a-3≤x → x≤4*a-2 → y≤5*a-2 → x+a≤y → P x :=
    fun p _ _ _ _ => v.field.2.2 _ p _ (.inr (by omega)) (by unfold D;omega)
  simp only [Table.fits,tail,Bool.and_eq_true,Bool.or_eq_true,boolNot,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (b _).imp_right (fun t => ⟨fun p => t (j.mp (lift p (by omega) (by omega) (by omega) (by omega))),
      fun p => t (j.mp (lift p (by omega) (by omega) (by omega) (by omega)))⟩)
  · exact (b _).imp_right (fun t => fun p => t (k'.mp (lift p (by omega) (by omega) (by omega) (by omega))))
  exact (b _).imp_right (fun t => ⟨by rw [e t];decide,v.noP s (mt d.mp t) (by omega)⟩)

end
end MiddlePass.Table
