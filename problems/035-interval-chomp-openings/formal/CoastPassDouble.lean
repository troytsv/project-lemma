import CoastPassShelfQ
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


theorem lowerShelf (sz : Bounds a c k n) (h : Shelf a c k n i j P)
    (g : (x=3*a+(k+n) ∧ y=4*a) ∨
        4*a<x ∧ x<4*a+i ∧ 4*a<y ∧ y<4*a+i ∧ x≠y) (p : P x) (b : P y) :
    Shelf a c k n i j (duo a c P x y) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=h.l;have :=h.u;have :=h.ij;have :=h.v
  refine ⟨CrestPass.kept sz.toSize h.f (by omega) (by omega),
    h.l,h.u,h.ij,h.v,?_,fun z q=>h.t z q.1.1,?_⟩
  · intro z r
    unfold duo cut D
    rw [h.q z r]
    constructor
    · rintro ⟨⟨⟨u,v,q|q⟩,z⟩,d⟩
      · exact ⟨u,v,.inl q⟩
      exact ⟨u,v,by
        by_cases t : x=3*a+(k+n)
        · exact .inl (by omega)
        exact .inr ⟨⟨q,by omega⟩,by omega⟩⟩
    rintro ⟨u,v,q|⟨⟨b,z⟩,w⟩⟩
    · exact ⟨⟨⟨u,v,.inl q⟩,by omega⟩,by omega⟩
    exact ⟨⟨⟨u,v,.inr b⟩,by omega⟩,by omega⟩
  rcases g with g|g
  · rw [popEq (Q:=P)]
    · exact h.e
    intro z l u
    exact ⟨fun w=>w.1.1,fun q=>⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have d :=popDrop (Q:=cut a c P x) (show 4*a+1≤x by omega) g.2.1 p (by
    intro z l u;unfold cut D; exact and_congr_right fun _=>by omega)
  have e :=popDrop (Q:=duo a c P x y) (show 4*a+1≤y by omega) g.2.2.2.1
    (show cut a c P x y from ⟨b,by unfold D;omega⟩) (by
      intro z l u;unfold duo cut D; exact and_congr_right fun _=>by omega)
  have :=h.e
  omega

theorem doubleAux (sz : Bounds a c k n) (h : Shelf a c k n i j P) :
    Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    have :=h.l;have :=h.u;have :=h.ij;have :=h.v
    have recur {x y} (g : (x=3*a+(k+n) ∧ y=4*a) ∨
        4*a<x ∧ x<4*a+i ∧ 4*a<y ∧ y<4*a+i ∧ x≠y) (px : P x) (py : P y) :
        Answer a c P x y := by
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact ⟨px,⟨py,by unfold D;omega⟩,ih _ (t ▸ dec) (lowerShelf sz h g px py) rfl⟩
    have top (p : P (4*a)) : Answer a c P (3*a+(k+n)) (4*a) := by
      exact recur (.inl ⟨rfl,rfl⟩) ((h.q _ (by omega)).mpr ⟨by omega,by omega,.inr p⟩) p
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases b : x≤3*a
    · exact low sz h x b ⟨p,d⟩
    by_cases l : 4*a<x
    · have r : x<4*a+i := by
        obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
        have :=h.t z p;omega
      obtain ⟨y,l₁,l₂,py,ne⟩:=popOther l r p h.e
      exact (recur (.inr ⟨l,r,l₁,l₂,Ne.symm ne⟩) p py).reject ⟨p,d⟩
    by_cases w : x=4*a
    · subst x;exact ((top p).flip (by unfold D;omega)).reject ⟨p,d⟩
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases e : z=k+n
    · subst z
      have g :=(h.q _ (by omega)).mp p
      exact (top (g.2.2.resolve_left (by simp))).reject ⟨p,d⟩
    by_cases h₁ : z=1
    · subst z
      obtain ⟨y,g,u,py⟩ : ∃ y, 2≤y ∧ y<k+n ∧ P (3*a+y) := by
        by_cases r : j=n+1
        · exact ⟨n+2,by omega,by omega,(h.q _ (by omega)).mpr (by omega)⟩
        exact ⟨n+1,by omega,by omega,(h.q _ (by omega)).mpr (by omega)⟩
      exact ((fork sz h g u py).flip (by unfold D;omega)).reject ⟨p,d⟩
    exact (fork sz h (by omega) (by omega) p).reject ⟨p,d⟩

theorem double (s : Bounds a c k n) (f : Room a c (3*a) P)
    (l : 2≤i) (u : i≤n) (ij : i<j) (v : j<k+n)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (4*a))))
    (t : ∀ z, P (4*a+z) → z<i) (e : pop P (4*a+1) (4*a+i)%2=0) :
    Loss a c off P := doubleAux s ⟨f,l,u,ij,v,q,t,e⟩

#print axioms double
end
end Screen.Coast.Narrow
