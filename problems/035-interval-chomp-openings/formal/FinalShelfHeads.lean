import FinalShelfRun
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


def lost (b : Bool) : Joint := ⟨b,true,false,false⟩
def crown (b : Bool) : Joint := ⟨b,true,false,true⟩

def start (x y r : Bool) (t : Joint) (p b : Nat) : PairState :=
  let s := openAt (lost x) (crown y) t (if r then 16 else 7)
  ⟨s,s,(p+space x+space y+space t.q)%2,(b+space t.h)%2,
    t.q || (!y && x)⟩

def dual (z : Joint) : PairState :=
  ⟨openAt (lost true) (lost true) z 16,
    openAt (lost true) Profile.solid z 16,
    0,space z.h,true⟩

theorem beginSolo (x y r : Bool) {t : Joint} (g : t ∈ glyphs)
    (p b : Nat) (e : (p+b)%2=r.toNat) : start x y r t p b ∈ soloStates := by
  have z : (glyphs.all fun t => [true,false].all fun x => [true,false].all fun y =>
      [true,false].all fun r => [0,1].all fun p => [0,1].all fun b =>
        if (p+b)%2=r.toNat then decide (start x y r t p b ∈ soloStates) else true)=true := by
    decide +kernel
  have b' (u : Bool) : u ∈ [true,false] := by cases u <;> decide
  have r' (j : Nat) : j%2 ∈ [0,1] := by simp;omega
  have m := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp z _ g) _ (b' x))
      _ (b' y)) _ (b' r)) _ (r' p)) _ (r' b)
  rw [ite_eq_left (show (p%2+b%2)%2=r.toNat by omega),decide_eq_true_eq] at m
  unfold start at m ⊢
  rw [show (p+space x+space y+space t.q)%2=(p%2+space x+space y+space t.q)%2 by omega,
    show (b+space t.h)%2=(b%2+space t.h)%2 by omega]
  exact m

theorem beginDual {z : Joint} (g : z ∈ glyphs) (p : z.q=true) : dual z ∈ dualStates := by
  have d : (glyphs.all fun z => if z.q then decide (dual z ∈ dualStates) else true)=true := by
    decide +kernel
  have t := List.all_eq_true.mp d _ g
  simpa only [p,↓reduceIte,decide_eq_true_eq] using t

theorem lostAt (p : P (2*a+i)) (b : ¬P (2*a+k+i)) (t : ¬P (3*a+k+i)) :
    joint a k P i=lost (ink P (3*a+i)) := by
  simp only [joint,lost,onB.mpr p,offB.mpr b,offB.mpr t]

theorem crownAt (p : P (2*a+i)) (b : P (2*a+k+i)) (t : ¬P (3*a+k+i)) :
    joint a k P i=crown (ink P (3*a+i)) := by
  simp only [joint,crown,onB.mpr p,onB.mpr b,offB.mpr t]

theorem glyphAt (p : P (2*a+i)) (b : P (2*a+k+i)) : joint a k P i ∈ glyphs := by
  unfold joint
  rw [onB.mpr p,onB.mpr b]
  cases ink P (3*a+i) <;> cases ink P (3*a+k+i) <;> decide

#print axioms beginSolo
#print axioms beginDual

end UpperShelf
end
end Screen.DuoPass.FifthHigh
