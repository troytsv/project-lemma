import DuoPassJState
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}


theorem Position.without (s : Bounds a c k m) (b : Light a c k m)
    (g : Position a c k m j t P)
    (l : 4*a+k+3≤y) (u : y<5*a) (py : P y) :
    Loss a c off (duo a c P (3*a+1) y) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  let R := duo a c P (3*a+1) y
  change Loss a c off R
  have f : Room a c (3*a) R := kept s.toSize g.f (by omega) (by omega)
  have q0 : R (3*a) := ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have q1 : ¬R (3*a+1) := fun h=>h.1.2 (.inl rfl)
  have eq (z) (t : 3*a+2≤z) (w : z≤4*a) : R z ↔ P z :=
    ⟨fun h=>h.1.1,fun h=>⟨⟨h,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have top (z) (v : R z) : z≤4*a ∨ (4*a+k+(j+1)≤z ∧ z<5*a) := by
    have :=g.top z v.1.1;have :=v.1.2;unfold D at this;omega
  rcases g.lay with h|⟨i,h⟩
  · refine b f q0 q1 top ⟨h.lower,h.upper,h.odd,?_,?_,?_,?_,?_,?_⟩ ?_ ?_
    · exact (eq _ (by omega) (by omega)).mpr g.q2
    · exact mt (eq _ (by omega) (by omega)).mp g.miss
    · exact (eq _ (by omega) (by omega)).mpr g.nextP
    · intro z p v e r
      rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)];exact h.lo z p v e r
    · intro z p v e
      rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)];exact h.hi z p v e
    · intro z p v;exact (eq _ (by omega) (by omega)).mpr (h.mid _ p v)
    · obtain ⟨i,t,v,p⟩:=g.arc s
      exact ⟨i,t,v,fun z l u=>(eq _ (by omega) (by omega)).mpr (p _ l u)⟩
    have dec := popDrop (Q:=R) l u py (by
      intro z a b;unfold R;rw [duo_eq];unfold Gone D;exact and_congr_right fun _=>by omega)
    have :=g.odd;omega
  have :=h.lower;have :=h.upper;have :=h.even
  have xy := h.unique s g l u py
  have cap : ∀ z, R z → z≤4*a := by
    intro z p;rcases top _ p with v|v
    · exact v
    exact False.elim (p.2 (.inl (xy.trans (h.unique s g (by omega) v.2 p.1.1).symm)))
  by_cases a' : i=m
  · subst i
    refine Word.check s ⟨f,q0,q1,cap⟩ ((eq _ (by omega) (by omega)).mpr g.q2)
      true g.l h.lower g.o (mt (eq _ (by omega) (by omega)).mp g.miss)
      ((eq _ (by omega) (by omega)).mpr g.nextP) ?_ ?_ ?_ ?_ (by simp) ?_
    · intro z l u o n
      rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)]
      exact h.lo _ l (by omega) o (by omega) n
    · intro z l u;exact (eq _ (by omega) (by omega)).mpr (h.band _ (by omega) (by omega))
    · intro z l u
      exact iff_of_true ((eq _ (by omega) (by omega)).mpr (by rw [Nat.add_assoc];exact h.band _ (by omega) (by omega))) (.inr rfl)
    · exact iff_of_false (mt (eq _ (by omega) (by omega)).mp
        (by rw [show 4*a=3*a+k+(m+1) by omega];exact h.high))
        (fun no=>no ((eq _ (by omega) (by omega)).mpr (by rw [Nat.add_assoc];exact h.band _ (by omega) (by omega))))
    intro _
    obtain ⟨z,l,u,e,p⟩:=h.extra rfl
    exact ⟨mt (eq _ (by omega) (by omega)).mp (by rw [show 4*a=3*a+k+(m+1) by omega];exact h.high),
      mt (eq _ (by omega) (by omega)).mp h.low,(eq _ (by omega) (by omega)).mpr (h.band m (by omega) (by omega)),
      z,l,u,e,mt (eq _ (by omega) (by omega)).mp p⟩
  refine Narrow.bare s f q0 cap (.inr ?_) (leftZero ?_ q1) ?_
  · rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),show 4*a=3*a+k+m+1 by omega]
    exact (h.hi m (by omega) (by omega) s.e (by omega)).symm
  · rw [popEq (Q:=CrestPass.hole a P) (by intro z l u;exact not_congr (eq _ (by omega) (by omega)))]
    exact g.debt
  apply maxTwo (i:=1) (j:=2)
  intro z l u t;exact False.elim (t ((eq _ (by omega) (by omega)).mpr (g.mid s _ (by omega) (by omega))))

theorem Position.noOne (s : Bounds a c k m) (b : Light a c k m)
    (g : Position a c k m j t P) : ¬goodAt a c off P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  rintro ⟨_,h⟩
  obtain ⟨y,l,u,p⟩:=popPoint (show pop P (4*a+k+3) (5*a)≠0 by have :=g.odd;omega)
  exact (recursion.mp h).2 ⟨y,⟨p,by unfold D;omega⟩,g.without s b l u p⟩

theorem Position.noY (s : Bounds a c k m) (b : Light a c k m)
    (g : Position a c k m j t P) (l : 4*a+k+3≤y) (u : y<5*a) : ¬goodAt a c off P y := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  rintro ⟨p,h⟩
  have t:=g.without s b l u p;rw [swapped] at t
  exact (recursion.mp h).2 ⟨3*a+1,⟨g.q1,by unfold D;omega⟩,t⟩

#print axioms Position.without

end
end Screen.DuoPass.Y.Jump

