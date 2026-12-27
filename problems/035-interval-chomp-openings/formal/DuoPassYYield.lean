import DuoPassYSwitch
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem wing (s : Bounds a c k m) (n : EvenY a c k m)
    (g : OpenOdd a c k m P) (l : 4*a+k+3≤z) (u : z<5*a) (v : P z) :
    Loss a c off (duo a c P (3*a+1) z) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R := duo a c P (3*a+1) z
  have q (j) (b : 3≤j) (t : j≤a) : R (3*a+j) ↔ P (3*a+j) := by
    exact ⟨fun b=>b.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have q0 : R (3*a) := ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have q1 : ¬R (3*a+1) := fun w=>w.1.2 (.inl rfl)
  have q2 : ¬R (3*a+2) := fun w=>g.q2 w.1.1
  have f : Room a c (3*a) R := kept s.toSize g.f (by omega) (by omega)
  have top (y) (d : R y) : y≤4*a ∨ (4*a+k+3≤y ∧ y<5*a) := by
    have :=g.t _ d.1.1;have :=d.1.2;unfold D at this;omega
  have lo (j) (l : 3≤j) (u : j<m) (e : P (3*a+j) ↔ P (3*a+j+1)) :
      R (3*a+j) ↔ R (3*a+j+1) := by
    rw [Nat.add_assoc] at e ⊢;rw [q _ (by omega) (by omega),q _ (by omega) (by omega)];exact e
  have hi (j) (l : 4≤j) (u : j≤m) (e : P (3*a+k+j) ↔ P (3*a+k+j+1)) :
      R (3*a+k+j) ↔ R (3*a+k+j+1) := by
    rw [Nat.add_assoc (3*a), Nat.add_assoc (3*a) (k+j)] at e ⊢
    rw [q _ (by omega) (by omega),q _ (by omega) (by omega)];exact e
  rcases g.paired with h|⟨i,h⟩
  · refine n.smooth f q0 q1 q2 top
      ⟨fun j l u e=>lo _ l u (h.lo _ l u e),fun j l u e=>hi _ l u (h.hi _ l u e),
       fun j l u=>(q j (by omega) (by omega)).mpr (h.mid _ l u)⟩ ?_ ?_
    · obtain ⟨j,t,r,b⟩:=g.cover s
      exact ⟨j,t,r,fun _ l u=>(q _ (by omega) (by omega)).mpr (b _ l u)⟩
    have d := popDrop (Q:=R) l u v (by
      intro y l u
      exact ⟨fun b=>⟨b.1.1,fun h=>b.2 (.inl h.symm)⟩,fun b=>⟨⟨b.1,by unfold D;omega⟩,
        by unfold D;omega⟩⟩)
    have :=g.odd;unfold R at d;omega
  have :=h.lower;have :=h.upper
  refine collision s f q0 q1 q2 ?_ (i:=i)
    ⟨h.lower,h.upper,h.even,fun z l u=>(q _ (by omega) (by omega)).mpr (h.band _ l u),
     fun d=>h.low d.1.1,fun d=>h.high d.1.1,
     fun j l u e x=>lo _ l u (h.lo _ l u e x),fun j l u e x=>hi _ l u (h.hi _ l u e x)⟩
  intro y d;rcases top y d with h'|⟨l',u'⟩
  · exact h'
  have :=unique s g.f h l u v
  have :=unique s g.f h l' u' d.1.1
  exact False.elim (d.2 (.inl (by omega)))

theorem punch (s : Bounds a c k m) (n : EvenY a c k m)
    (g : OpenOdd a c k m P) (l : 3≤j) (u : j≤a) (v : P (3*a+j))
    (e : pop (cut a c P (3*a+j)) (4*a+k+3) (5*a)%2=0) :
    Loss a c off (duo a c P (3*a+j) (4*a+1)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R := duo a c P (3*a+j) (4*a+1)
  have q (z) (b : 3≤z) (t : z≤a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠j := by
    exact ⟨fun w=>⟨w.1.1,fun h=>w.1.2 (.inl (by omega))⟩,
      fun w=>⟨⟨w.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have q0 : R (3*a) := ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have q1 : R (3*a+1) := ⟨⟨g.q1,by unfold D;omega⟩,by unfold D;omega⟩
  have q2 : ¬R (3*a+2) := fun w=>g.q2 w.1.1
  have f : Room a c (3*a) R := kept s.toSize g.f (by omega) (by omega)
  have top (z) (d : R z) : z≤4*a ∨ (4*a+k+3≤z ∧ z<5*a) := by
    have :=g.t _ d.1.1;have :=d.2;unfold D at this;omega
  rcases g.paired with h|⟨i,h⟩
  · refine n.rough f q0 q1 q2 top ⟨P,h,j,l,u,v,q⟩ ?_
    rw [popEq (Q:=cut a c P (3*a+j)) (by
      intro z t r;exact ⟨fun d=>d.1,fun d=>⟨d,by unfold D;omega⟩⟩)]
    exact e
  refine twoParity s f q0 q1 q2 ?_ ?_ (maxTwo (i:=j) (j:=j) ?_)
  · intro z p;rcases top z p with l|⟨l,u⟩
    · exact l
    obtain ⟨y,t,r,d,b⟩:=popOther l u p.1 e
    have :=unique s g.f h l u p.1.1
    have :=unique s g.f h t r d.1;omega
  · have d := popDrop (Q:=R) (l:=3*a+3) (r:=4*a+1) (by omega) (by omega) v (by
      intro z l u;obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤z by omega)
      rw [q _ (by omega) (by omega)];apply and_congr_right;intro;omega)
    have o:=g.even;unfold block at o;unfold R at d;omega
  intro z t r d
  have b : ¬(P (3*a+z) ∧ z≠j) := mt (q z (by omega) (by omega)).mpr d
  exact .inl (Classical.byContradiction fun n=>b ⟨g.mid s z t (by omega),n⟩)

#print axioms wing
#print axioms punch

end
end Screen.DuoPass.Y

