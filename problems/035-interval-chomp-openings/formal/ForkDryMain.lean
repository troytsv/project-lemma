import ForkDryShape
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


theorem Mesh.opened (s : Bounds a c k m) (h : Mesh a c k m P) (z : hs a P%2=0) :
    ¬Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rcases h.choose s z with b|⟨j,l,u,p,r⟩
  · exact b
  exact fun g=>(Interval.recursion.mp g).2 ⟨_,p,(h.go s l u r).loss s (synced s)
    (by rw [Dawn.dual s p (by omega) (by omega)];omega)⟩

theorem Dry.even (s : Bounds a c k m) (h : Dry a c k m i P)
    (v : 2≤j) (w : j<a) (p : P (3*a+j)) (r : ys a k (cut a c P (3*a+j))%2=0) :
    Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  refine dryEven s h.f ((h.q 0 (by omega)).mpr (by omega)) ((h.q _ (by omega)).mpr (by omega))
    (fun _ l u=>(h.q _ (by omega)).mpr (by omega)) h.one (by rw [h.countQ s]) (by omega) h.hi
    (fun p=>(h.q _ (by omega)).mp p rfl)
    (fun _ p l=>by have :=h.cap _ p l;omega) ?_ h.right v w p r
  have d:=h.countX s
  rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
    popSingle (l:=4*a+1) (r:=4*a+2) (by omega) (by omega) h.one (by intro z l v p;omega)] at d
  omega

theorem Dry.middle (s : Bounds a c k m) (h : Dry a c k m i P)
    (v : 2≤j) (w : j<k+m) (p : P (3*a+j)) (r : ys a k (cut a c P (3*a+j))%2=1) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  let R:=cut a c P (3*a+j)
  have d : hs a R%2=0 := by unfold R;rw [Dawn.dual s p (by omega) (by omega),h.countQ s]
  have f : Room a c (3*a) R:=⟨h.f.toReady.keep s.toSize (by omega),fun t l v=>⟨h.f.haveAt t l v,by unfold D;omega⟩⟩
  have q (z) (l : z≤a) : R (3*a+z) ↔ z≠i ∧ z≠j := by
    unfold R cut;rw [h.q _ l];unfold D;omega
  have ao : R (4*a) := by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega
  have hm : R (3*a+(k+m)):=(q _ (by omega)).mpr (by omega)
  have q0 : R (3*a) := ⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩
  have q1 : R (3*a+1):=(q _ (by omega)).mpr (by omega)
  have x1 : R (4*a+1):=⟨h.one,by unfold D;omega⟩
  rintro ⟨_,g⟩
  by_cases e : j=2
  · refine Mesh.opened (P:=R) s ⟨f,q0,q1,by rw [q _ (by omega)];omega,x1,?_,ao,hm,r⟩ d g
    intro z t l;have :=h.cap _ t.1 l;have :=t.2;unfold D at this;omega
  have two : R (3*a+2) := (q _ (by omega)).mpr (by omega)
  refine (Interval.recursion.mp g).2 ⟨_,two,solo (P:=cut a c R (3*a+2)) s
    (kept s.toSize h.f (by omega) (by omega)) ⟨q0,by unfold D;omega⟩ ⟨q1,by unfold D;omega⟩
    (fun p=>p.2 (.inl rfl)) ⟨x1,by unfold D;omega⟩ ?_ ⟨ao,by unfold D;omega⟩
    ⟨hm,by unfold D;omega⟩ (by rw [Dawn.dual s two (by omega) (by omega)];omega) ?_⟩
  · intro z t l;have :=h.cap _ t.1.1 l;have :=t.2;unfold D at this;omega
  unfold ys
  rw [popEq (Q:=R) (by intro z l u;apply and_iff_left_of_imp;intro p;have :=h.cap _ p.1 (by omega);unfold D;omega)]
  exact r

#print axioms Dry.middle
#print axioms Dry.even
end
end Screen.DuoPass.Middle
