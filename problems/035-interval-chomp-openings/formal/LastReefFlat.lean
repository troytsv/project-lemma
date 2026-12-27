import LastReefBase
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

abbrev down (m : Nat) (P:Board) := pop P (2*m-2) (6*m-2)+1
abbrev up (m : Nat) (P:Board) := pop P (6*m-2) (6*m+1)

structure Flat (a c m : Nat) (P:Board)  : Prop extends Rest a c m P where
  empty : ∀ z,P z → z<6*m+1
  dry : ∀ z,a≤z→z<a+(m-3)→¬P z

variable (e:Edge a c m) (p:Flat a c m P)
include e p

theorem Flat.keep (l:2*m-2≤x) (d:x≠a-1) : Flat a c m (cut a c P x) :=
  ⟨p.toRest.step e l d,fun z h=>p.empty z h.1,fun z u w h=>p.dry z u w h.1⟩

theorem Flat.only (g:goodAt a c (play a m) P x) : 2*m-2≤x ∧ x≠a-1 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have miss:¬x=a-1:=by
    rintro rfl
    have t:=(takeJ e p.head).mp (recursion.mp g.2).1
    exact p.dry _ (by omega) (by omega) t.1
  refine ⟨?_,miss⟩
  by_cases u:x<m-2
  · have v:=((pMove e p.f p.head p.pin u).mp g).1
    rw [Wn,pop0 (by intro y l t;exact p.dry y (by omega) (by omega))] at v
    omega
  have :=p.f.1 x g.1;unfold coast at this;omega

omit p in
theorem Flat.takeLower (l:2*m-2≤x) (u:x<6*m-2) (h:P x) :
    down m (cut a c P x)+1=down m P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have d:=popDrop (Q:=cut a c P x) l u h
    (fun z l u=>and_congr_right fun _=>by unfold D;omega)
  unfold down;omega

theorem Flat.takeUpper (l:6*m-2≤x) (h:P x) :
    up m (cut a c P x)+1=up m P ∧ down m (cut a c P x)=down m P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  refine ⟨popDrop l (p.empty _ h) h (fun z l u=>and_congr_right fun _=>by unfold D;omega),?_⟩
  unfold down;rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by unfold D;omega))]

theorem Flat.choose (o:down m P%2=1) : ∃ x, P x ∧ 2*m-2≤x ∧ x<6*m-2 ∧ x≠a-1 ∧
    up m (cut a c P x)=0 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  by_cases t:up m P=0
  · unfold down at o
    obtain ⟨x,l,u,b,g⟩:=popOther (by omega:2*m-2≤a-1) (by omega:a-1<6*m-2) p.pin (by omega)
    refine ⟨x,b,l,u,g,?_⟩
    unfold up at *
    apply pop0;intro z l u r
    have :=popDrop (Q:=fun y=>P y ∧ y≠z) l u r.1 (by intros;rfl);omega
  obtain ⟨y,l,u,b⟩:=popPoint t
  refine ⟨2*m-2,p.f.2.2 y b _ (.inr ⟨by omega,.inr (.inl (by omega))⟩)
    (by unfold D;omega),by omega,by omega,by omega,?_⟩
  exact pop0 fun _ _ _ h=>h.2 (by unfold D;omega)

#print axioms Flat.only
#print axioms Flat.choose
end
end EvenG.LastFront.Reef
