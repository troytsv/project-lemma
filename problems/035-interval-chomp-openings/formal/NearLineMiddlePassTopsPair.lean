import NearLineMiddlePassTopsBreak
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1800000

open Anchor.Reserve
variable {u v w q d : Nat}

namespace Tops
open Switch


def State (a c i : Nat) (P : Board) := IsleSix a c i P ∧ Kind a c P

abbrev Reply (a c i : Nat) (P : Board) (t : Nat) :=
  Hall.Answer a c (State a c i) (cut a c P (3*a+t))

theorem pairBack (s : Size a c) (f : IsleSix a c i P) (p : P x) (q : P y) (d : x≠y)
    (l : 3*a≤x) (j : 3*a≤y) (v : x<3*a+(c-2)) (b : y<3*a+(c-2))
    (e : 3*a+t=x ∨ 3*a+t=y) (k : Kind a c (duo a c P x y)) : Reply a c i P t := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  exact Anchor.again p q d (by omega) (by omega) e ⟨(f.keep s l v).keep s j b,k⟩

theorem below (s : Size a c) (f : IsleSix a c i P) (r : 3*a+t<y)
    (v : y≤3*a+(c-2)) (p : P (3*a+t)) (tr : Trace P (3*a) y d)
    (k : ∀ Q : Board, Trace Q (3*a) y d →
      (∀ z,y≤z → z<3*a+(c-2) → (Q z ↔ P z)) → Kind a c Q) : Reply a c i P t := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  obtain ⟨j,b,h,q,u,g,w⟩:=tr.partner (by omega) r p
  apply pairBack s f q u (by omega) b (by omega) (by omega) (by omega) g
  exact k _ (w _ (fun _ _ _=>duoBefore (by omega) (by omega)))
    (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))

theorem dropY (s : Size a c) (four : IsleFull a c) (f : IsleSix a c i P) (k : Kind a c P)
    (l : t<c-2) (p : P (3*a+t)) (dawn : Dawn a c (cut a c P (3*a+t)))
    (ready : Ready a c (cut a c P (3*a+t)) ∨ BriefPoint a c (cut a c P (3*a+t))) :
    Reply a c i P t := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  have g:=((k.term s).stats s).1
  apply Or.inl
  apply yPair s four (f.keep s (by omega) (by omega)) dawn _ ready
  have e:=dPop (a:=a) (c:=c) (by omega) (by omega : 3*a≤3*a+t) (by omega : 3*a+t<3*a+(c-2)) p
  unfold weight at *;omega

theorem triple (s : Size a c) (four : IsleFull a c) (f : IsleSix a c i P) (v : Top3 a c P)
    (l : t<c-2) (p : P (3*a+t)) : Reply a c i P t := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  obtain ⟨tr,k⟩:=v
  by_cases b:t<c-5
  · exact below s f (by omega) (by omega) p tr
      (fun _ d q=>.inl ⟨d,fun _ j h=>(q _ j h).mpr (k _ j h)⟩)
  have h : Trace (cut a c P (3*a+t)) (3*a) (3*a+(c-5)) 3 :=
    tr.byEq (fun _ _ _=>and_iff_left (by unfold D;omega))
  apply dropY s four f (.inl ⟨tr,k⟩) l p ⟨_,by omega,h⟩
  by_cases j:t=c-4
  · exact .inr ⟨c-5,by omega,survives (k _ (by omega) (by omega)) (by omega) (by omega),
      ⟨_,h⟩,by intros;omega⟩
  exact .inl (.inl (survives (k _ (by omega) (by omega)) (by omega) (by omega)))


end Tops

end
end NearPass.Index
