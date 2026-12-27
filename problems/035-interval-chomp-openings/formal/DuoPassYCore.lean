import DuoPassY
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem startOne {u v w : Joint} (h : (s,b) ∈ rim)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs)
    (d : b + space u.q + gap v + gap w + x = 1)
    (a1 : u.h=true) (a2 : v.h=true) (a3 : w.h=true) :
    (openAt u v w s,x) ∈ inner true := by
  have f : rim.all (fun p => glyphs.all fun r => glyphs.all fun t =>
      glyphs.all fun z =>
        if p.2 + space r.q + gap t + gap z ≤ 1 ∧ r.h=true ∧ t.h=true ∧ z.h=true then
          decide ((openAt r t z p.1,1-(p.2 + space r.q + gap t + gap z)) ∈ inner true)
        else true) = true := by decide +kernel
  have z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp f _ h) _ hu) _ hv) _ hw
  simp only [ite_eq_left (And.intro (show b+space u.q+gap v+gap w≤1 by omega)
    (And.intro a1 (And.intro a2 a3))),decide_eq_true_eq] at z
  rwa [show 1-(b+space u.q+gap v+gap w)=x by omega] at z

theorem Core.loss (sz : Size a c k m) (e : m%2=0) (w : 3*m≤k+1) (p : Core a c m i P) :
    Loss a c off P := by
  have := sz.sum; have := sz.offset; have := sz.big; have := p.low; have := p.high
  have q0 := (p.q 0 (by omega)).mpr (by omega)
  have q1 : ¬P (3*a+1) := fun h => (p.q 1 (by omega) |>.mp h).1 rfl
  have d : pop (CrestPass.hole a P) 2 (k+m) = 1 := by
    have h : CrestPass.hole a P i := fun z => ((p.q _ (by omega)).mp z).2 rfl
    apply popSingle (by omega) (by omega) h
    intro j l u g
    unfold CrestPass.hole at g; rw [p.q _ (by omega)] at g; omega
  have f : pop (CrestPass.hole a P) (m+1) (k+1) ≤ 2 := by
    rw [pop0]; omega
    intro z u v g; exact g ((p.q _ (by omega)).mpr (by omega))
  refine readBoard sz e (by omega) p.f q0 p.stop f ?_
  intro n a' eq h g
  have high (j) (l : m-2≤j) (u : j≤m) : (joint a k P j).h=true := by
    apply onB.mpr
    rw [Nat.add_assoc]
    exact (p.q _ (by omega)).mpr (by omega)
  rw [onB.mpr p.top]
  apply runIn n (fun j l u => g j l (by omega)) q1
  rw [←eq] at h d; rw [splitCount _ _ _ _ (by omega)] at d
  exact startOne h (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
    (g _ (by omega) (by omega)) d (high _ (by omega) (by omega))
    (high _ (by omega) (by omega)) (high _ (by omega) (by omega))

#print axioms Core.loss

end
end Screen.DuoPass.Y

