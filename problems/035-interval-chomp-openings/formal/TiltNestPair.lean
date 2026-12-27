import TiltNestGarden
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem Garden.upstairs (s : Bounds a c k m) (u : Garden a c k m b g h t P)
    (p : P x) (r : 4*a≤x) : ∃ y,cut a c P x y ∧ Garden a c k m b g h t (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  obtain ⟨l,w⟩ := u.cap x p r
  obtain ⟨y,j,z,q,d⟩ := popOther (by omega : 4*a+k+1≤x) (by omega) p u.ev
  obtain ⟨e,_,count⟩ := Narrow.upperPair (by omega) (by omega) (by omega) z p q d.symm c
  refine ⟨y,⟨q,by unfold D;omega⟩,u.l,u.ge,u.le,u.top,u.hE,u.tE,u.gO,u.width,u.clear,
    (u.f.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun _ l=>(e _ (by omega)).trans (u.d _ l),fun _ l=>(e _ (by omega)).trans (u.q _ l),
    fun _ l r=>(e _ (by omega)).trans (u.hh _ l r),fun _ l r p=>u.dark _ l r p.1.1,
    fun _ l r v=>(e _ (by omega)).trans ((u.pair _ l r v).trans (e _ (by omega)).symm),
    fun _ p h=>u.cap _ p.1.1 h,?_⟩
  have y' := count (4*a+k+1) (5*a) (by omega) (by omega) j z (by omega)
  have old :=u.ev;unfold ys at old ⊢;omega

theorem Garden.lower (s : Bounds a c k m) (u : Garden a c k m b g h t P)
    (r : h<t) : ∃ y,cut a c P (2*a+(k+t)) y ∧
    Garden a c k m b g h (t-2) (duo a c P (2*a+(k+t)) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  let R := duo a c P (2*a+(k+t)) (2*a+(k+(t-1)))
  have eq (z) (l : z<3*a+k+(t-1)) (v : z<2*a+(k+(t-1)) ∨ 3*a≤z) : R z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨2*a+(k+(t-1)),⟨(u.d _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    u.l,u.ge,by omega,by omega,u.hE,by omega,u.gO,u.width,u.clear,
    (u.f.keep s.toSize (by omega)).keep s.toSize (by omega),?_,
    fun _ l=>(eq _ (by omega) (.inr (by omega))).trans (u.q _ l),
    fun _ l r=>(eq _ (by omega) (.inr (by omega))).trans (u.hh _ l r),?_,
    fun _ l v z=>(eq _ (by omega) (.inr (by omega))).trans
      ((u.pair _ l (by omega) z).trans (eq _ (by omega) (.inr (by omega))).symm),
    fun _ p h=>u.cap _ p.1.1 h,?_⟩
  · intro z l;simp only [duo,cut,D,u.d z l];omega
  · intro z l v p
    by_cases y:t<z
    · exact u.dark _ y v p.1.1
    exact p.2 (by unfold D;omega)
  have same : ys a k R=ys a k P := by
    apply popEq;intro z y d
    exact ⟨fun p=>p.1.1,fun p=>by have :=u.cap _ p (by omega);exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  exact same.symm ▸ u.ev

theorem Garden.mate (s : Bounds a c k m) (u : Garden a c k m b g h t P)
    (l : h<i) (r : i≤t) (p : P (3*a+k+i)) :
    ∃ y,cut a c P (3*a+k+i) y ∧ Garden a c k m b g h t (duo a c P (3*a+k+i) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  let j := if i%2=0 then i-1 else i+1
  have je : (i%2=0 ∧ j=i-1) ∨ (i%2=1 ∧ j=i+1) := by unfold j;split <;>omega
  have q : P (3*a+k+j) := by
    rcases je with ⟨w,v⟩|⟨w,v⟩
    · rw [v];exact (u.pair i l r w).mp p
    apply (u.pair j (by omega) (by omega) (by omega)).mpr
    rwa [show j-1=i by omega]
  let R := duo a c P (3*a+k+i) (3*a+k+j)
  have eq (z) (v : z≤3*a+k+h) : R z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨3*a+k+j,⟨q,by unfold D;omega⟩,u.l,u.ge,u.le,u.top,u.hE,u.tE,u.gO,u.width,u.clear,
    (u.f.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun _ l=>(eq _ (by omega)).trans (u.d _ l),fun _ l=>(eq _ (by omega)).trans (u.q _ l),
    fun _ l r=>(eq _ (by omega)).trans (u.hh _ l r),fun _ l r p=>u.dark _ l r p.1.1,
    ?_,fun _ p h=>u.cap _ p.1.1 h,?_⟩
  · intro z l v e
    simp only [duo,cut,and_assoc,u.pair z l v e];apply and_congr_right;intro;unfold D;omega
  have same : ys a k R=ys a k P := by
    apply popEq;intro z y d
    exact ⟨fun p=>p.1.1,fun p=>by have :=u.cap _ p (by omega);exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  exact same.symm ▸ u.ev
#print axioms Garden.upstairs
#print axioms Garden.lower
#print axioms Garden.mate

end Croft
end
end Screen.DuoPass.FifthHigh

