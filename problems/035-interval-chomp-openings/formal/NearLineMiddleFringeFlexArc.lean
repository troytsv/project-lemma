import NearLineMiddleFringeFlexFire
import NearLineMiddleAnchorReserveCascade
import NearLineMiddleAnchorPenRet
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

def trimF (a c : Nat) (P : Board) : Board := fun z=>P z ∧ (z<2*a+k a c ∨ 3*a≤z)

theorem trimLo (l:z<2*a+k a c) : trimF a c P z ↔ P z:=and_iff_left (.inl l)
theorem trimHi (l:3*a≤z) : trimF a c P z ↔ P z:=and_iff_left (.inr l)

theorem trimDuo : trimF a c (duo a c P x y) = duo a c (trimF a c P) x y :=by
  funext z;apply propext;unfold trimF;rw [duoEq,duoEq]
  exact ⟨fun ⟨⟨p,j⟩,e⟩=>⟨⟨p,e⟩,j⟩,fun ⟨⟨p,e⟩,j⟩=>⟨⟨p,j⟩,e⟩⟩

theorem trimGone (h:∀ z,2*a+k a c≤z → z<3*a → ¬P z) : trimF a c P=P:=by
  funext z;apply propext
  refine ⟨And.left,fun p=>⟨p,?_⟩⟩
  by_cases g:2*a+k a c≤z ∧ z<3*a
  · exact False.elim (h _ g.1 g.2 p)
  omega

structure Arc (a c r u : Nat) (P : Board) : Prop extends Frame a c P where
  stage : Stage a c r u (trimF a c P)
  top : r<c-3
  full : ∀ z,a+(c-3)≤z → z<2*a → P z
  far : ∀ z,2*a+k a c≤z → z<3*a → P z →
    2*a+k a c+r≤z ∧ z<3*a-1 ∧ ∀ j,j<c-2 → ¬P (a+j) → 2*a+k a c+j≤z
  even : F a c P%2=0

def Arcs (a c : Nat) (P : Board) := ∃ r u,Arc a c r u P

theorem Arc.pos (f : Arc a c r u P) : 1≤r:=f.stage.pos
theorem Arc.front (f : Arc a c r u P) (i) (v:i<r) : P (a+i):=(f.stage.prefixB _ v).1
theorem Arc.row (f : Arc a c r u P) (z) (d:2*a≤z) (v:z<2*a+k a c) : P z ↔ z<2*a+r:=by
  have :=f.top;rw [←trimLo (P:=P) v];apply f.stage.row _ d;unfold k at v;omega
theorem Arc.roof (f : Arc a c r u P) (z) (p:P z) : z<3*a+r:=by
  by_cases e:3*a≤z
  · exact f.stage.roof _ ((trimHi e).mpr p)
  omega

theorem Arc.count (s : Size a c) (f : Arc a c r u P) :
    U a P (c-2)%2=(r+1)%2 ∧ above a P%2=r%2:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  unfold U above
  rw [popEq (Q:=trimF a c P) (fun _ _ _=>(trimLo (by omega)).symm),
    popEq (l:=a) (r:=2*a) (Q:=trimF a c P) (fun _ _ _=>(trimLo (by omega)).symm)]
  exact f.stage.count s

theorem Arc.small (s : Size a c) (f : Arc a c r u P) : T a P (c-2)=r:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  unfold T;rw [popEq (Q:=trimF a c P) (fun _ _ _=>(trimLo (by omega)).symm)]
  exact (f.stage.cnt s).1

theorem Arc.free (s : Size a c) (f : Arc a c r u P) : AFree a c P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  apply LowC.aQuiet s (lowLaw s) (Table.highRule s) f.toFrame (f.front 0 (by omega))
  intro i v e q
  by_cases b:i=c-2
  · subst i;have :=f.count s;rw [f.small s];omega
  have :=LowC.oneAt (f.full (2*a-2) (by omega) (by omega)) (l:=a+k a c+i) (r:=2*a)
    (by omega) (by omega) (by omega) (by omega) e q
  omega

end Flex
end
end NearPass.Index
