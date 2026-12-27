import FanFifthRowsCrown
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
namespace Crown
variable (s : Bounds a c k m) (h : Crown a c k m P)
include s h

omit s in
theorem back
    (e : ys a k (cut a c P x)%2≠0) :
    ∃ y,4*a+k<y ∧ y<5*a ∧ P y ∧ D a c x y := by
  apply Classical.byContradiction;intro d;apply e
  unfold ys
  rw [popEq (Q:=P) (by intro z l u;exact and_iff_left_of_imp fun q r=>d ⟨z,l,u,q,r⟩)]
  exact h.high

theorem reject (r : ∀ j,2≤j → j≤m → P (3*a+j) → ¬goodAt a c off P (3*a+j))
    (first : ¬goodAt a c off P (3*a+1))
    (right : ∀ x,4*a+k<x → x≤5*a → P x → ¬goodAt a c off P x)
    (descend : ∀ y,4*a+k<y → y<5*a → P y → Loss a c off (duo a c P y (5*a))) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,w⟩
  by_cases l : x≤3*a
  · exact Narrow.allLow s h.f h.low h.head (h.hi _ (by omega) (by omega)) _ l ⟨p,w⟩
  by_cases u : x≤3*a+m
  · by_cases f:x=3*a+1
    · subst x;exact first ⟨p,w⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    exact r j (by omega) (by omega) p ⟨p,w⟩
  by_cases v : x≤4*a
  · by_cases e : ys a k (cut a c P x)%2=0
    · exact (h.clear s p (by omega) v e).reject ⟨p,w⟩
    obtain ⟨y,a',b,q,d⟩:=h.back e
    have t:=descend _ a' b q
    have eq : cut a c (duo a c P y (5*a)) x=cut a c P x := by
      funext z;apply propext
      refine ⟨fun v=>⟨v.1.1.1,v.2⟩,fun v=>⟨⟨⟨v.1,?_⟩,?_⟩,v.2⟩⟩
      · have :=h.cap _ v.1;have :=v.2;unfold D at *;omega
      have :=h.cap _ v.1;have :=v.2;unfold D at *;omega
    exact (Interval.recursion.mp t).2 ⟨x,⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩,by rwa [eq]⟩
  by_cases t:x≤4*a+m
  · exact (h.cross s p (by omega) t).reject ⟨p,w⟩
  have :=h.cap _ p
  exact right _ (by omega) (by omega) p ⟨p,w⟩

theorem cutTwo (p : P y) (l : 4*a+k<y) (u : y<5*a) :
    let R:=duo a c P y (5*a)
    (∀ z,z≤4*a+m → (R z ↔ P z)) ∧ Room a c (3*a) R ∧
    (∀ z,R z → z<5*a) ∧ ys a k R%2=1 ∧ hs a R%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P y (5*a)
  have low (z) (w : z≤4*a+m) : R z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨low,kept s.toSize h.f (by omega) (by omega),?_,?_,?_⟩
  · intro z v;have :=h.cap _ v.1.1;have :=v.2;unfold D at this;omega
  · have d:=popDrop (Q:=R) (by omega : 4*a+k+1≤y) u p (by
      intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    have :=h.high;unfold ys at *;unfold R at d;omega
  unfold hs
  rw [popEq (Q:=CrestPass.hole a P) (by intro z l u;exact not_congr (low _ (by omega)))]
  exact h.hole
end Crown
end
end Screen.DuoPass.FanFifth
