import DuoPassOddTilt
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Tides
open Islands Screen.DuoPass.FifthHigh
variable {l u r' : Nat}


theorem Rough.fromX (s : Bounds a c k n) (h : Rough a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1)
    (p : P x) (l : 4*a+2≤x) (u : x≤4*a+n) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have q:=h.mid s (n+1) (by omega) (by omega)
  suffices b : Answer a c P (3*a+(n+1)) x from (b.flip (by unfold D;omega)).reject
  refine h.adjust s d (by omega) (by omega) q ⟨p,by unfold D;omega⟩ (by omega) ?_ ?_
  · have r:=popDrop (Q:=duo a c P (3*a+(n+1)) x) l (by omega : x<4*a+n+1) p (by
      intro z e g;unfold duo cut D; simp only [and_assoc];exact and_congr_right
        (fun _=>by omega))
    have :=h.left;omega
  rw [pop0 (by intro z l u p;exact p.1.2 (by unfold D;omega))]

theorem Rough.fromY (s : Bounds a c k n) (h : Rough a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1)
    (p : P x) (l : 4*a+k+1≤x) (u : x<5*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.floorY s p l u
  suffices b : Answer a c P (3*a+2) x from (b.flip (by unfold D;omega)).reject
  refine h.adjust s d (by omega) (by omega) (h.q2 s) ⟨p,by unfold D;omega⟩ (by omega) ?_ ?_
  · rw [pop0 (by intro z l u p;exact p.1.2 (by unfold D;omega))]
  have r:=popDrop (Q:=duo a c P (3*a+2) x) l u p (by
    intro z e g;unfold duo cut D; simp only [and_assoc];apply and_congr_right
    intro f;have :=h.floorY s f e g;omega)
  have :=h.right;omega

#print axioms Rough.fromY

end Tides
end
end Screen.Coast.Narrow
