import GapPassFrontLine
namespace Screen.Coast.Wing
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open CrestPass Narrow Narrow.Shore
namespace Front
variable {u b q : Nat}


theorem fits (s : Bounds a c k n) (d : Dock a c k P) (e : bounds n t u)
    (top : ∀ z,4*a<z → (P z ↔ 4*a+2≤z ∧ z≤4*a+k+t ∧ z≠4*a+k+u+1)) :
    UnitLine a c k n t u P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;unfold bounds at e
  refine ⟨⟨⟨d.floor.toReady,fun _ l u=>d.floor.haveAt _ l (by omega)⟩,
    fun _ l u=>d.floor.haveAt _ (by omega) (by omega),?_⟩,e,top⟩
  intro z p
  by_cases l : 4*a<z
  · have :=(top z l).mp p;omega
  exact .inl (by omega)

theorem front (s : Bounds a c k n) (m : Mirror a c n) (x) (l : a-2≤x) (u : x≤a) :
    Fixed a c n (flat a c x) 0 (lowReply a n (x+n-a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let t:=if x=a then n else n+1
  have w : t=n ∧ x=a ∨ t=n+1 ∧ x<a := by unfold t;split <;>omega
  refine UnitLine.rule (t:=t) s m (fits s (light s l) (by unfold bounds;omega) ?_)
    (by omega) (by omega) s.e (.inl rfl)
  intro z b
  unfold flat back
  rw [and_iff_right (prepared s _ (by omega))]
  omega

theorem third (s : Bounds a c k n) (m : Mirror a c n) (x) (l : a-2≤x) (u : x<a) :
    Fixed a c n (last a c n x) 0 (lowReply a (n-2) (n-2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine UnitLine.rule (t:=n-2) s m (fits s (finalDock s l u) (by unfold bounds;omega) ?_)
    (by omega) (by omega) (by omega) (.inr (by omega))
  intro z b
  unfold last duo clear raised cut D back other
  rw [and_iff_right (prepared s _ (by omega))]
  omega

#print axioms front
#print axioms third
end Front
end
end Screen.Coast.Wing
