import WetEndHeader
import CrestPassDawnShift
import CoastPassXMatch
namespace Screen.Coast.Wet
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast.Narrow Screen.DuoPass.FifthHigh Screen.DuoPass.FifthHigh.ZeroRead
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

structure Even (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  cap : ∀ z,P z → z<4*a+k+2
  debt : Narrow.even a P
  parity : pop P (4*a+1) (4*a+k+2)%2=0
  mode : ¬P (4*a+1) ∨ (¬P (4*a) ∧ ¬P (3*a+(k+m)))
  stock : reserve a k m P
  safe : P (3*a+(k-1)) ∨ P (3*a+(k-2)) ∨ ∀ z,P z → z≤4*a+m

theorem Even.loss (s : Bounds a c k m) (g : Even a c k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    obtain ⟨j,l,u,_,q⟩:=g.stock 0
    have b : ∃ j,m<j ∧ j≤k ∧ P (3*a+j) := ⟨j,l,u,q⟩
    have floor : Loss a c off (trim a P) := by
      have h : Room a c (3*a) (trim a P) := by
        refine ⟨⟨⟨fun _ p=>g.f.ok.1 _ p.1,?_⟩,fun x l u=>⟨g.f.gen _ l u,by omega⟩⟩,
          fun x l u=>⟨g.f.haveAt _ l u,by omega⟩⟩
        rintro y ⟨p,t⟩ z w d e
        exact ⟨g.f.ok.2 y p z w d e,by omega⟩
      refine bareAny s h ⟨g.q0,by omega⟩ (fun _ p=>p.2) (.inl ⟨g.q1,by omega⟩) ?_
        ⟨j,l,u,q,by omega⟩
      rw [popEq (Q:=hole a P) (by intro i l u;exact not_congr (and_iff_left (by omega)))]
      exact g.debt
    by_cases z : ∃ y,4*a<y ∧ P y
    case neg => exact bareAny s g.f g.q0 (fun _ p=>Nat.le_of_not_gt fun w=>z ⟨_,w,p⟩) (.inl g.q1) g.debt b
    obtain ⟨y,h,w⟩:=z
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    have cap:=g.cap _ p
    by_cases d : x≤3*a
    · rcases g.safe with v|v|v
      · exact Narrow.allLow s g.f g.q0 g.q1 v _ d ⟨p,r⟩
      · exact Narrow.Shift.allLow s g.f g.q0 g.q1 v _ d ⟨p,r⟩
      exact Narrow.localLow s g.f g.q0 g.q1 b v g.debt _ d ⟨p,r⟩
    by_cases up : 4*a<x
    · obtain ⟨z,lo,hi,tz,ne⟩:=popOther up cap p g.parity
      obtain ⟨eq,_,ct⟩:=upperPair up (by omega) (by omega) (by omega) p tz (Ne.symm ne) c
      have dec := size_down (Q:=duo a c P x z) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      apply (recursion.mp r).2
      refine ⟨z,⟨tz,by unfold D;omega⟩,ih _ (t ▸ dec)
        ⟨CrestPass.kept s.toSize g.f (by omega) (by omega),(eq _ (by omega)).mpr g.q0,(eq _ (by omega)).mpr g.q1,
        fun i p=>g.cap i p.1.1,?_,?_,?_,?_,?_⟩ rfl⟩
      · unfold Narrow.even
        rw [popEq (Q:=hole a P) (by intro i l u;exact not_congr (eq _ (by omega)))]
        exact g.debt
      · have dc:=ct (4*a+1) _ up cap lo hi (by omega);unfold duo at dc;have :=g.parity;omega
      · exact g.mode.imp (fun n p=>n p.1.1) (fun n=>⟨fun p=>n.1 p.1.1,fun p=>n.2 p.1.1⟩)
      · intro y
        obtain ⟨j,b,h,n,f⟩:=g.stock y
        exact ⟨j,b,h,n,(eq _ (by omega)).mpr f⟩
      exact g.safe.imp (eq _ (by omega)).mpr (Or.imp (eq _ (by omega)).mpr (fun u z b=>u z b.1.1))
    by_cases er : ∀ y,P y → 4*a<y → D a c x y
    · have cutEq : cut a c P x = cut a c (trim a P) x := by
        funext z;apply propext
        exact ⟨fun v=>⟨⟨v.1,Nat.le_of_not_gt fun b=>v.2 (er _ v.1 b)⟩,v.2⟩,fun v=>⟨v.1.1,v.2⟩⟩
      exact (recursion.mp floor).2 ⟨x,⟨p,by omega⟩,by rwa [←cutEq]⟩
    have qx : 3*a+1<x := by
      apply Nat.lt_of_not_ge;intro a₁
      exact er (fun z p v=>by have :=g.cap _ p;unfold D;omega)
    obtain ⟨z,low,high,b₂,pr,early,last⟩ :
        ∃ z, 3*a<z ∧ z<x ∧ z≤3*a+2 ∧ P z ∧ (∀ y,P y → 4*a<y → D a c z y) ∧
          (z≠3*a+1 ∨ (¬P (4*a) ∧ ¬P (3*a+(k+m)))) := by
      rcases g.mode with v|v
      · have bound:=g.cap _ w
        have span : 4*a+2≤y := by apply Nat.le_of_not_gt;intro d;rw [show y=4*a+1 by omega] at w;exact v w
        have kill : ∀ y,P y → 4*a<y → D a c (3*a+2) y := by
          intro z p l
          have :=g.cap _ p;have : z≠4*a+1:=by intro b;subst z;exact v p
          unfold D;omega
        have ne : x≠3*a+2:=by rintro rfl;exact er kill
        have m:=(Gap.physicalD s.region).mp (kill _ w h)
        exact ⟨3*a+2,by omega,by omega,by omega,g.f.ok.2 _ w _ (prepared s (3*a+2) (by omega)) m.1 m.2,kill,.inl (by omega)⟩
      exact ⟨3*a+1,by omega,qx,by omega,g.q1,fun z p l=>by have :=g.cap _ p;unfold D;omega,.inr v⟩
    obtain ⟨j,b,u,ne,w⟩:=g.stock x
    apply (recursion.mp r).2
    refine ⟨_,⟨pr,by unfold D;omega⟩,bareAny s (CrestPass.kept s.toSize g.f (by omega) (by omega))
      ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩
      (fun _ p=>Nat.le_of_not_gt fun l=>p.2 (early _ p.1.1 l)) ?_
      (two (by omega) (by omega) low (by omega) p pr (by omega) g.debt c) ?_⟩
    · rcases last with d|d
      · exact .inl ⟨⟨g.q1,by unfold D;omega⟩,by unfold D;omega⟩
      rw [Nat.add_assoc]
      exact .inr (iff_of_false (fun p=>d.1 p.1.1) (fun p=>d.2 p.1.1))
    exact ⟨j,b,u,⟨w,by unfold D;omega⟩,by unfold D;omega⟩
#print axioms Even.loss
end
end Screen.Coast.Wet
