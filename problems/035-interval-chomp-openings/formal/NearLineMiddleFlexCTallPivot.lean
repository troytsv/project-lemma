import NearLineMiddleFlexCTallCore
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Tall
open Anchor.Reserve Switch
variable {u v q d : Nat}

theorem tailOrInitial (s : Size a c) (hi:u<c-2) (r:Run P (3*a) (3*a+u)) (odd:pop P (3*a+u) (3*a+(c-2))%2=1)
    (p:P (3*a+u)) (next:u+1<c-2 → ¬P (3*a+(u+1))) (n:¬Bad a c P) :
    Tail a c P u ∨ (u%2=0 ∧ u+1<c-2 ∧ ¬P (3*a+(u+1)) ∧ ∀ z,3*a≤z → z≤3*a+u → P z) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  by_cases h:c-5≤u
  · left;left
    refine ⟨h,?_⟩
    intro z j e g
    have t:z≠3*a+(u+1):=fun d=>next (by omega) (d ▸ g)
    have f:=next (by omega)
    rw [NearRim.popAdd _ (j:=3*a+(u+1)) (by omega) (by omega),
      NearRim.popAdd _ (l:=3*a+(u+1)) (j:=z) (by omega) (by omega),
      popfull (l:=3*a+u) (by intro i l t;rw [show i=3*a+u by omega];exact p),
      pop0 (l:=3*a+(u+1)) (by intro i l t;rw [show i=3*a+(u+1) by omega];exact f),
      popfull (l:=z) (by intro i l t;rw [show i=z by omega];exact g)] at odd
    omega
  have f:=next (by omega)
  by_cases o:u%2=1
  · left;right
    refine ⟨o,by omega,f,?_⟩
    apply Classical.byContradiction;intro m
    apply n
    refine ⟨u,u+3,by omega,o,by omega,by omega,by omega,odd,.inr ⟨rfl,?_⟩⟩
    intro z j e
    rcases show z=3*a+u ∨ z=3*a+(u+1) ∨ z=3*a+(u+2) by omega with rfl|rfl|rfl
    · exact iff_of_true p rfl
    · exact iff_of_false f (by omega)
    exact iff_of_false m (by omega)
  obtain ⟨t,d,k,w,m,e⟩:=runSuffix r
  by_cases first : t=3*a
  · right;refine ⟨by omega,by omega,f,?_⟩
    intro z l h;by_cases g : z=3*a+u
    · exact g.symm ▸ p
    exact e _ (by omega) (by omega)
  have v:=m.resolve_left first
  apply False.elim;apply n
  refine ⟨t-3*a-1,u+2,by omega,by omega,by omega,by omega,by omega,?_,.inl ?_⟩
  · rw [show 3*a+(t-3*a-1)=t-1 by omega,NearRim.popAdd _ (j:=t) (by omega) (by omega),
      NearRim.popAdd _ (l:=t) (j:=3*a+u) (by omega) (by omega),
      pop0 (l:=t-1) (by intro i b v';rw [show i=t-1 by omega];exact v),popfull e]
    omega
  intro z b h
  by_cases d:z=t-1
  · subst z;exact iff_of_false v (by omega)
  by_cases j:z=3*a+(u+1)
  · subst z;exact iff_of_false f (by omega)
  by_cases y:z=3*a+u
  · subst z;exact iff_of_true p (by omega)
  exact iff_of_true (e _ (by omega) (by omega)) (by omega)


theorem belowBad (s : Size a c) (n : ¬Bad a c P)
    (e : ∀ z,3*a<z → z<3*a+(c-2) → (Q z ↔ P z)) : ¬Bad a c Q := by
  have :=s.offset
  rintro ⟨q,v,j,o,d,l,w,t,f⟩
  apply n
  rw [popEq (Q:=P) (fun z b h=>e _ (by omega) h)] at t
  refine ⟨q,v,j,o,d,l,w,t,?_⟩
  rcases f with f|⟨r,f⟩
  · left;intro z b h;rw [←e z (by omega) (by omega),f _ b h]
  exact .inr ⟨r,fun z b h=>(e _ (by omega) (by omega)).symm.trans (f _ b h)⟩

def Reserve (a c : Nat) (P : Board) :=
  ∃ u,u<c-2 ∧ P (3*a+u) ∧ Run P (3*a) (3*a+u) ∧ Tail a c P u

theorem pivot (s : Size a c) (r : Run3 a c P)
    (b : j<c-2) (p : P (3*a+j)) (f : ¬Bad a c Q)
    (e : ∀ z,3*a≤z → z<3*a+(c-2) → (Q z ↔ P z ∧ z≠3*a+j)) :
    weight a c Q%2=1 ∧ (Reserve a c Q ∨
      j%2=1 ∧ ∀ z,3*a≤z → z≤3*a+j → P z) := by
  have :=s.offset
  have d:=popDrop (P:=P) (Q:=Q) (by omega : 3*a≤3*a+j) (by omega : 3*a+j<3*a+(c-2)) p e
  have :=runCount r
  have odd : pop Q (3*a) (3*a+(c-2))%2=1 := by omega
  refine ⟨odd,?_⟩
  obtain ⟨z,l,h,t,g,q,d⟩:=maxTraceOdd (by omega) odd
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le l
  rcases tailOrInitial s (by omega) t g q (fun _=>by rw [←Nat.add_assoc];exact d (by omega)) f with w|⟨o,v,y,k⟩
  · exact .inl ⟨_,by omega,q,t,w⟩
  have full : ∀ z,3*a≤z → z≤3*a+u → P z := fun z l h=>
    ((e _ l (by omega)).mp (k _ l h)).1
  have a' : P (3*a+(u+1)) := by
    apply Classical.byContradiction;intro m
    have g :=boundary r (by omega) (by omega) m
    rw [popfull (fun z l h=>full z l (by omega))] at g
    omega
  have : j=u+1 := by
    apply Classical.byContradiction;intro n
    exact y ((e _ (by omega) (by omega)).mpr ⟨a',by omega⟩)
  right;refine ⟨by omega,?_⟩
  intro z l h
  by_cases g : z=3*a+j
  · exact g.symm ▸ p
  exact full _ l (by omega)

#print axioms pivot
end Tall
end
end NearPass.Index
