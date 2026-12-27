import CoastPassBareAny
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


def even (a : Nat) (P : Board) := pop (CrestPass.hole a P) 1 (a+1)%2=0

theorem toggle (l : 3*a<x) (u : x≤4*a) (p : P x) (c : Nat) :
    pop (CrestPass.hole a P) 1 (a+1)+1 = pop (CrestPass.hole a (cut a c P x)) 1 (a+1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  apply popDrop (x:=i) (by omega) (by omega) (fun p=>p.2 (.inl rfl))
  intro j e v
  unfold CrestPass.hole cut D
  by_cases h : j=i
  · subst j; simp [p]
  have : 3*a+j≠3*a+i := by omega
  constructor
  · intro d
    exact ⟨fun p=>d p.1,h⟩
  rintro ⟨g,_⟩ t; exact g ⟨t,by omega⟩

theorem two (l : 3*a<x) (u : x≤4*a) (r : 3*a<y) (w : y≤4*a)
    (p : P x) (q : P y) (d : x≠y) (e : even a P) (c : Nat) :
    even a (duo a c P x y) := by
  have z:=toggle l u p c
  have v:=toggle r w (show cut a c P x y from ⟨q,by unfold D;omega⟩) c
  unfold even duo; unfold even at e
  rw [←v,←z]
  omega

theorem upperPair (l : 4*a<x) (u : x<5*a) (r : 4*a<y) (w : y<5*a)
    (p : P x) (q : P y) (d : x≠y) (c : Nat) :
    (∀ z, z≤4*a → (duo a c P x y z ↔ P z)) ∧
    (∀ z, z<5*a → (duo a c P x y z ↔ P z ∧ z≠x ∧ z≠y)) ∧
    (∀ b t, b≤x → x<t → b≤y → y<t → t≤5*a →
      pop (duo a c P x y) b t + 2 = pop P b t) := by
  refine ⟨fun _ _=>⟨fun z=>z.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩,?_,?_⟩
  · intro z h
    simp only [duo,cut,D,and_assoc]
    exact and_congr_right fun _=>by omega
  intro b t h e f g a'
  have s:=popDrop (Q:=cut a c P x) h e p (by
    intro z a b; unfold cut D;exact and_congr_right fun _=>by omega)
  have t:=popDrop (Q:=duo a c P x y) f g (show cut a c P x y from ⟨q,by unfold D;omega⟩) (by
    intro z a b;unfold duo cut D;exact and_congr_right fun _=>by omega)
  omega

theorem prepared (sz : Bounds a c k n) (x : Nat) (l : 2*a≤x) :
    Physical.Board a c x := by
  have := sz.sum;have :=sz.offset;have :=sz.l
  refine ⟨by omega,?_⟩
  rw [←Physical.monoid sz.region.2.1,Interval.member sz.region];omega

theorem localLow (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (v : ∃ j, n<j ∧ j≤k ∧ P (3*a+j))
    (cap : ∀ y, P y → y≤4*a+n) (d : even a P) (x : Nat) (b : x≤3*a) :
    ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  by_cases r : x≤2*a+k ∨ x=3*a
  · exact lowD sz f q0 q1 x r
  have g : Room a c (3*a) (trim a P) := by
    refine ⟨⟨⟨fun x p=>f.ok.1 _ p.1,?_⟩,fun x l u=>⟨f.gen _ l u,by omega⟩⟩,
      fun x l u=>⟨f.haveAt _ l u,by omega⟩⟩
    rintro y ⟨p,t⟩ z w d e
    exact ⟨f.ok.2 y p z w d e,by omega⟩
  obtain ⟨j,l,u,q⟩:=v
  have w : Loss a c off (trim a P) := by
    refine bareAny sz g ⟨q0,by omega⟩ (fun _ p=>p.2) (.inl ⟨q1,by omega⟩) ?_
      ⟨j,l,u,q,by omega⟩
    rw [popEq (Q:=CrestPass.hole a P)]
    · exact d
    intro i l u
    unfold CrestPass.hole trim
    rw [and_iff_left (by omega)]
  have t : cut a c P x=cut a c (trim a P) x := by
    funext z;apply propext
    refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
    have d:=p.2;unfold D at d;have :=cap z p.1;omega
  rintro ⟨p,e⟩
  exact (recursion.mp w).2 ⟨x,⟨p,by omega⟩,by rwa [←t]⟩

#print axioms localLow
end
end Screen.Coast.Narrow
