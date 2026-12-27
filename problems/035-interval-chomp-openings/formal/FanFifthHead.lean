import FanFifthEarly
import DuoPassYRise
namespace Screen.DuoPass.FanFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Current.Wide.Arch.CrestPass Current.Wide.Arch.CrestRead Current.Wide.Arch.Profile
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
variable {b s : Nat}
theorem headOff {u v w : Joint} (h : (s,b) ∈ rim)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs)
    (d : b + space u.q + gap v + gap w + x = 1)
    (a1 : u.h=false) (a2 : v.h=true) (a3 : w.h=true) :
    (openAt u v w s,x) ∈ inner false := by
  have f : rim.all (fun p => glyphs.all fun r => glyphs.all fun t =>
      glyphs.all fun z =>
        if p.2 + space r.q + gap t + gap z ≤ 1 ∧ r.h=false ∧ t.h=true ∧ z.h=true then
          decide ((openAt r t z p.1,1-(p.2 + space r.q + gap t + gap z)) ∈ inner false)
        else true) = true := by decide +kernel
  have z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp f _ h) _ hu) _ hv) _ hw
  simp only [ite_eq_left (And.intro (show b+space u.q+gap v+gap w≤1 by omega)
    (And.intro a1 (And.intro a2 a3))),decide_eq_true_eq] at z
  rwa [show 1-(b+space u.q+gap v+gap w)=x by omega] at z


def shut (a c k m : Nat) (P : Board) := duo a c P (3*a+(k+m)) (4*a)

theorem closed (sz : Size a c k m) (e : m%2=0) (w : 3*m≤k+1)
    (p : Y.Core a c m i P) : Loss a c off (shut a c k m P) := by
  have := sz.sum;have := sz.offset;have := sz.big;have := p.low;have := p.high
  let R := shut a c k m P
  have q (j) (b : j<a) : R (3*a+j) ↔ j≠1 ∧ j≠i ∧ j≠k+m := by
    unfold R shut duo cut D;rw [p.q _ b];omega
  have q0 := (q 0 (by omega)).mpr (by omega)
  have q1 : ¬R (3*a+1) := fun h => ((q 1 (by omega)).mp h).1 rfl
  have d : pop (CrestPass.hole a R) 2 (k+m) = 1 := by
    have h : CrestPass.hole a R i := fun z => ((q _ (by omega)).mp z).2.1 rfl
    apply popSingle (by omega) (by omega) h
    intro j l u g
    unfold CrestPass.hole at g; rw [q _ (by omega)] at g; omega
  have f : pop (CrestPass.hole a R) (m+1) (k+1) ≤ 2 := by
    rw [pop0]; omega
    intro z u v g; exact g ((q _ (by omega)).mpr (by omega))
  have zero : ¬R (4*a) := fun h => h.2 (.inl rfl)
  refine readBoard (P:=R) sz e (by omega) (kept sz p.f (by omega) (by omega)) q0
    (fun _ h=>p.stop _ h.1.1) f ?_
  intro n a' eq h g
  have high (j) (l : m-2≤j) (u : j<m) : (joint a k R j).h=true := by
    apply onB.mpr; rw [Nat.add_assoc]
    exact (q _ (by omega)).mpr (by omega)
  rw [offB.mpr zero]
  apply runIn n (fun j l u => g j l (by omega)) q1
  rw [←eq] at h d; rw [splitCount _ _ _ _ (by omega)] at d
  refine headOff h (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
    (g _ (by omega) (by omega)) d ?_ (high _ (by omega) (by omega)) (high _ (by omega) (by omega))
  apply offB.mpr;rw [Nat.add_assoc, q _ (by omega)];omega

#print axioms closed
end
end Screen.DuoPass.FanFifth
