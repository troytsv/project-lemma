import CrestPassFork
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Fork
open Dawn


theorem Forked.pair (s : Bounds a c k m) (h : Forked a c k m i P) (l : 4*a+k<x)
    (p : P x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.hi;have :=h.lo
  have :=h.cap _ p (by omega)
  let R:=duo a c P (3*a+1) x
  have q (j) (l : j<a) : R (3*a+j) ↔ j≠i ∧ j≠k+m ∧ j≠1 := by
    unfold R;rw [duo_eq,h.q j l];unfold Gone D;omega
  have z : P (3*a+1):=(h.q _ (by omega)).mpr (by omega)
  refine ⟨z,⟨p,by unfold D;omega⟩,paired (P:=R) s (kept s.toSize h.f (by omega) (by omega))
    ⟨⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    (fun p=>p.1.2 (.inl rfl)) (fun j l u=>(q _ (by omega)).mpr (by omega)) ?_ ?_ ?_ ?_ ?_⟩
  · intro y p v;have :=h.cap _ p.1.1 (by omega);have :=p.1.2;unfold D at this;omega
  · change hs a (cut a c (cut a c P (3*a+1)) x)%2=0
    rw [extra (by omega),dual s z (by omega) (by omega)];have :=h.odd s;omega
  · have d:=popDrop (Q:=R) (by omega : 4*a+k+1≤x) (by omega : x<5*a) p (by
      intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro v
      have :=h.cap _ v (by omega);unfold Gone D;omega)
    have v:=h.oddY;unfold ys at v;omega
  · exact iff_of_false (by intro p;have :=h.cap _ p.1.1 (by omega);omega)
      (by rw [q _ (by omega)];omega)
  intro p;have :=h.cap _ p.1.1 (by omega);omega

theorem Forked.pass (s : Bounds a c k m) (h : Forked a c k m i P) (l : 2≤j) (u : j<a)
    (p : P (3*a+j)) (e : ys a k (cut a c P (3*a+j))%2=1) :
    Answer a c P (3*a+j) (3*a+(if j=2 then 3 else 2)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.hi;have :=h.lo
  generalize d : (if j=2 then 3 else 2)=b
  have v : (j=2 ∧ b=3) ∨ (j≠2 ∧ b=2) := by split at d <;> omega
  have t : cut a c P (3*a+j) (3*a+b):=⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  let R:=duo a c P (3*a+j) (3*a+b)
  have f : Rail a c k R:=by
    refine ⟨kept s.toSize h.f (by omega) (by omega),
      ⟨⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨h.one,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro x p w
    have :=h.cap _ p.1.1 w;have :=p.2;unfold D at this;omega
  have r : Odd a c k R:=by
    refine ⟨f,?_,?_,?_⟩
    · intro p;have z:=p.2;have :=p.1.2;unfold D at this z;omega
    · unfold R duo;rw [dual s t (by omega) (by omega),dual s p (by omega) u];have :=h.odd s;omega
    have y : ys a k R=ys a k (cut a c P (3*a+j)):=by
      apply popEq;intro y l u;apply and_iff_left_of_imp;intro p
      have :=h.cap _ p.1 (by omega);unfold D;omega
    rwa [y]
  exact ⟨p,t,r.loss s (evenTop s) (closeBoth s).1 (by
    intro g;have :=(h.q _ (by omega)).mp g.1.1;omega)⟩

#print axioms Forked.pass
#print axioms Forked.pair
end Fork

end
end Screen.DuoPass.FifthHigh
