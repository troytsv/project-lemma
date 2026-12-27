import GapPassWindMoves
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}

variable {u:Nat} {g:Bool}
variable (s:Bounds a c k n) (p:State a c k n h r P)
include s p

theorem State.cutH (b:7≤h) (l:h<i) (u:i≤r) (w:P (3*a+k+i)) :
    ∃ y,cut a c P (3*a+k+i) y ∧ State a c k n h r (duo a c P (3*a+k+i) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  obtain ⟨j,e,v⟩:∃ j,j%2=1 ∧ j≤r ∧ (i=j ∨ i=j-1):=by
    by_cases d:i%2=1
    · exact ⟨i,by omega⟩
    exact ⟨i+1,by omega⟩
  have eq:=p.blend (by omega) j (by omega) (by omega) e
  obtain ⟨y,a0,py⟩:∃ y,((i=j ∧ y=j-1) ∨ (i=j-1 ∧ y=j)) ∧ P (3*a+k+y):=by
    rcases v.2 with g|g
    · exact ⟨_,.inl ⟨g,rfl⟩,eq.mp (g ▸ w)⟩
    exact ⟨_,.inr ⟨g,rfl⟩,eq.mpr (g ▸ w)⟩
  let T:=duo a c P (3*a+k+i) (3*a+k+y)
  have hi (z) (d:z≤n):T (3*a+k+z) ↔ P (3*a+k+z) ∧ z≠j ∧ z≠j-1:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  refine ⟨_,⟨py,by unfold D;omega⟩,show State a c k n h r T from
    ⟨(p.f.keep s.toSize (by omega)).keep s.toSize (by omega),
    p.idx,?_,?_,?_,fun z l u q=>p.upper z l u q.1.1,?_,by intro;omega,fun z q=>p.cap z q.1.1,?_⟩⟩
  · intro z l u;unfold T duo cut D;rw [p.row z l u];omega
  · intro z u;unfold T duo cut D;rw [p.low z u];omega
  · intro z l u;rw [hi _ (by omega),p.high _ l u];omega
  · intro w z l u e;rw [hi _ (by omega),hi _ (by omega),p.blend w z l u e]
    exact and_congr_right fun _=>by omega
  unfold ys
  rw [popEq (Q:=P) (by intro z l u;exact ⟨fun t=>t.1.1,
    fun t=>by have :=p.cap _ t (by omega);exact ⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  exact p.parity

theorem State.cutY (l:4*a≤x) (w:P x) :
    ∃ y,cut a c P x y ∧ State a c k n h r (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.cap _ w l
  have e:=p.parity;unfold ys at e
  obtain ⟨y,m,u,py,d⟩:=popOther (by omega) (by omega) w e
  let T:=duo a c P x y
  have t (z) (v:z<4*a) : T z ↔ P z:=by
    unfold T duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
  refine ⟨y,⟨py,by unfold D;omega⟩,show State a c k n h r T from
    ⟨(p.f.keep s.toSize (by omega)).keep s.toSize (by omega),p.idx,
    fun z b g=>(t _ (by omega)).trans (p.row _ b g),fun z g=>(t _ (by omega)).trans (p.low _ g),
    fun z b g=>(t _ (by omega)).trans (p.high _ b g),fun z l u q=>p.upper z l u q.1.1,?_,?_,
    fun z q=>p.cap z q.1.1,?_⟩⟩
  · intro b z g v h;rw [t _ (by omega),t _ (by omega)];exact p.blend b z g v h
  · intro b;have :=State.large s p w l;omega
  have t':=dropTwo (a:=a) (c:=c) (l:=4*a+k+1) (b:=5*a) w py d.symm
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold ys T;unfold duo at t' ⊢;omega

#print axioms State.cutY
#print axioms State.cutH
end Wind
end
end Screen.Coast.GapPass
