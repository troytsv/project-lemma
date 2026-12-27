import CoastPassLightStep
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Screen.Coast Screen.Coast.Narrow
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def AtSeal (a c k m : Nat) : Prop :=
  ∀ {P : Board}, Room a c (3*a) P → P (3*a) → ¬P (3*a+1) →
    (∀ j, m<j → j≤k → P (3*a+j)) →
    (∀ x, P x → 4*a<x → 4*a+k<x ∧ x<5*a) →
    pop (CrestPass.hole a P) 1 (a+1)%2=0 → pop P (4*a+k+1) (5*a)%2=0 →
    (P (4*a) ↔ P (3*a+(k+m))) → (∃ t, 1≤t ∧ t<m ∧ P (4*a+(k+t))) →
    ¬goodAt a c off P (3*a-1)

theorem Foam.loss (s : Bounds a c k m) (d : Base a c k m)
    (lastGuard : AtSeal a c k m) (h : Foam a c k m j P) : Loss a c off P := by
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
    have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,g⟩
    have :=h.cap x p
    have step {y} (q : cut a c P x y) (v : Foam a c k m j (duo a c P x y)) : False := by
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact (recursion.mp g).2 ⟨y,q,ih _ (t ▸ dec) v rfl⟩
    by_cases b : 4*a<x
    · obtain ⟨y,l,u,w,e⟩:=popOther (by omega) (by omega) p h.ev
      exact step ⟨w,by unfold D;omega⟩ (h.step s x y p w (by omega) (.inl (by omega)))
    by_cases b' : ∃ z, P z ∧ 4*a<z
    · obtain ⟨z,q,v⟩:=b'
      obtain ⟨i,l,u,r⟩:=h.live s q v
      by_cases y : x≤3*a
      · by_cases r' : x=3*a-1
        · subst x
          have e : pop P (4*a+k+1) (5*a)%2=0 := by
            rw [Rim.popAdd _ (by omega : 4*a+k+1≤4*a+k+3) (by omega),
                pop0 (by intro z l u w;have :=h.cap z w;omega),Nat.zero_add]
            exact h.ev
          exact lastGuard h.f h.q0 h.q1 (fun z l u=>h.frame.mid z l (by omega))
            (fun z w l=>by have :=h.cap _ w;omega) (h.holes s) e (h.same s)
            ⟨i,by omega,u,by rwa [←Nat.add_assoc]⟩ ⟨p,g⟩
        exact h.under s d x y r' ⟨p,g⟩
      have xl : 3*a+2≤x := by
        by_cases w : x=3*a+1
        · exact False.elim (h.q1 (w ▸ p))
        omega
      by_cases w : x<3*a+(k+m)
      · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
        exact h.hit s d v (by omega) (by omega) ⟨p,g⟩
      by_cases q' : P (4*a+k+m)
      · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
        exact h.edge s d v (by omega) q' ⟨p,g⟩
      obtain ⟨y,l',u',q',e'⟩ : ∃ y, 4*a-1≤y ∧ y≤4*a ∧ P y ∧ x≠y := by
        by_cases r' : x=4*a
        · subst x
          exact ⟨_,by omega,by omega,(h.same s).mp p,by omega⟩
        rw [show x=3*a+(k+m) by omega] at p
        exact ⟨_,by omega,by omega,(h.same s).mpr p,by omega⟩
      exact step ⟨q',by unfold D;omega⟩ (h.step s x y p q' e'
        (.inr ⟨by omega,by omega,l',u',by assumption,i,l,u,r⟩))
    exact h.drop s d p (by omega) (fun z t r=>False.elim (b' ⟨z,t,r⟩)) g

theorem lightOf (s : Bounds a c k m) (d : Base a c k m) (lastGuard : AtSeal a c k m) :
    Light a c k m := by
  intro j P f u v r h e w
  exact Foam.loss s d lastGuard ⟨f,u,v,r,h,e,w⟩

#print axioms lightOf
end
end Screen.DuoPass.Y.Jump
