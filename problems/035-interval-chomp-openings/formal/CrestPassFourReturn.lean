import CrestPassFourPlay
import CrestPassShaded
import DuoPassWLive
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Quad
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


open Dawn
theorem bandRange (s : Bounds a c k m) (B : Band a c k (k+i) j P)
    (l : 4≤i) (u : i≤m) (r : j=4 ∨ j=5) (g : 4*a+k<x) (p : P x) :
    4*a+k+j<x ∧ x<4*a+k+i := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.top _ p (by omega)
  have t:¬D a c (3*a+j) x:=fun d=>((B.low _ (by omega) (by omega)).mp
    (B.f.toReady.down s.toSize (by omega) p d)).1 rfl
  have b:¬D a c (3*a+(k+i)) x:=fun d=>((B.low _ (by omega) (by omega)).mp
    (B.f.toReady.down s.toSize (by omega) p d)).2 rfl
  unfold D at t b;omega

theorem returnY (s : Bounds a c k m) (B : Band a c k (k+i) j P)
    (l : 4≤i) (u : i≤m) (e : i%2=0) (r : j=4 ∨ j=5) (v : ys a k P%2=1)
    (g : 4*a+k<x) (p : P x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (3*a+1) x
  have cap:= fun z y t=>bandRange (x:=z) s B l u r t y
  have :=cap _ p g
  have hi (j) (l' : 1≤j) (v : j≤m) : R (3*a+k+j) ↔ j≠i := by
    unfold R;rw [duo_eq,Nat.add_assoc (3*a) k,B.low _ (by omega) (by omega)]
    unfold Gone D;omega
  have top (z) (p : R z) (u : 4*a≤z) : 4*a+k+j<z ∧ z<4*a+k+i := by
    apply cap _ p.1.1;have :=B.top _ p.1.1 u;have d:=p.1.2;unfold D at d;omega
  have wv : Lake.Ripple (fun z=>R (3*a+k+z)) i m := by
    refine ⟨by omega,u,e,s.e,fun p=>(hi _ (by omega) u).mp p rfl,?_,?_⟩
    · intro j a b;exact (hi _ a (by omega)).mpr (by omega)
    intro j l u d;rw [hi _ (by omega) u,hi _ (by omega) (by omega)];omega
  have f:=kept s.toSize B.f (by omega : 3*a≤3*a+1) (by omega : 3*a≤x)
  have q (z) (v : z≤k) : R (3*a+z) ↔ z≠1 ∧ z≠j := by
    by_cases w : z=0
    · subst z;exact iff_of_true ⟨⟨B.q0,by unfold D;omega⟩,by unfold D;omega⟩ (by omega)
    unfold R;rw [duo_eq,B.low _ (by omega) (by omega)];unfold Gone D;omega
  have row (z) (t : 2*a≤z) (b : z<3*a) : R z ↔ z≤2*a+k+m :=
    iff_of_true (f.haveAt _ t b) (by omega)
  have high : ys a k R%2=0 := by
    have t:=popDrop (Q:=R) (by omega : 4*a+k+1≤x) (by omega : x<5*a) p (by
      intro i l r;unfold R;rw [duo_eq];apply and_congr_right;intro p
      have :=cap _ p (by omega);unfold Gone D;omega)
    unfold ys at v ⊢;omega
  refine ⟨B.q1,⟨p,by unfold D;omega⟩,?_⟩
  rcases r with rfl|rfl
  · exact State.loss s (h:=i) (r:=m) (P:=R)
      ⟨f.toReady,Nat.le_refl _,wv,row,q,by intros;omega,fun z p h=>by have :=top z p h;omega,high⟩
  have ru : Shade.Run (fun j=> j≠1 ∧ j≠5) 4 :=
    ⟨by omega,by omega,by simp,by simp,fun _ l u e=>by dsimp;omega,fun _ l=>by dsimp;omega⟩
  exact Shade.State.loss s (h:=i) (r:=m) (P:=R)
      ⟨f.toReady,Nat.le_refl _,wv,row,ru,by omega,q,by intros;omega,fun z p h=>by have :=top z p h;omega,high⟩

#print axioms returnY

end Quad
end
end Screen.DuoPass.FifthHigh

