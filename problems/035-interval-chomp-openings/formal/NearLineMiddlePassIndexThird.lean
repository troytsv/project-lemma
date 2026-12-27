import NearLineMiddlePassIndexOne
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

structure Three (a c : Nat) (P : Board) : Prop extends Frame a c P where
  row : ∀ z, a≤z → z<2*a → (P z ↔ z≠a+3)
  zero : P (2*a)
  two : P (2*a+2)
  last : P (3*a-1)
  fieldC : ∀ z, 2*a≤z → P z → z=2*a ∨ z=2*a+2 ∨ 2*a+k a c+3≤z ∧ z<3*a
  odd : Anchor.far a c P%2=1

def ThirdLaw (a c : Nat) := ∀ {P}, Three a c P → Loss a c off P

theorem third (s : Size a c) (law : ThirdLaw a c) (f : Frame a c P)
    (row : ∀ z, a≤z → z<2*a → P z)
    (start : P (2*a)) (two : P (2*a+2))
    (l : 2*a+k a c+3≤h) (u : h<3*a-1)
    (endpt : ∀ z, 2*a+k a c+3≤z → z<3*a → (P z ↔ z≠h))
    (d : ¬P (3*a)) : Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset;have := s.even
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+1) (a+3)
  have g : ∀ z, 2*a≤z → Q z → z=2*a ∨ z=2*a+2 ∨ 2*a+k a c+3≤z ∧ z<3*a := by
    intro z j p
    have : z≠3*a := fun e=>d (e ▸ p.1.1)
    have := p.1.2;have := p.2;unfold D at *;omega
  have m : ∀ z, 2*a+k a c+3≤z → z<3*a → (Q z ↔ z≠h) := by
    intro z j t;unfold Q;rw [duoEq,endpt _ j t];unfold D;omega
  apply refute (y:=a+3)
  refine ⟨survives (row _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply law (P:=Q)
  refine ⟨duoFrame f (by omega) (by omega),?_,
    ⟨⟨start,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨two,by unfold D;omega⟩,by unfold D;omega⟩,(m _ (by omega) (by omega)).mpr (by omega),g,?_⟩
  · intro z j t;unfold Q;rw [duoEq,and_iff_right (row _ j t)];unfold D;omega
  have cnt := cutCount l (show h<3*a by omega) m
  unfold Anchor.far
  rw [Gap.add _ (j:=2*a+k a c+3) (by omega) (by omega),
    pop0 (l:=2*a+k a c) (by intro z j t p;have := g _ (by omega) p;omega)]
  omega

theorem Face.third (s : Size a c) (law : ThirdLaw a c) (f : Face a c i n P)
    (l : k a c+3≤i) (w : on n .z) (y : on n .y) (x : on n .x) (o : on n .o=false) :
    Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset;have := f.hi
  have ke : k a c=a+1-c := rfl
  apply Index.third s law f.toFrame f.fullB (f.before s (by omega) (by omega))
    (f.before s (by omega) (by omega)) (h:=2*a+i) (by omega) (by omega) _ (f.stamp.not .o o)
  intro z j t
  by_cases v : z<3*a-3
  · exact f.fullC _ (by omega) v
  apply iff_of_true _ (by omega)
  rcases (show z=3*a-3 ∨ z=3*a-2 ∨ z=3*a-1 by omega) with rfl|rfl|rfl
  · exact f.stamp.has .z w
  · exact f.stamp.has .y y
  exact f.stamp.has .x x

end
end NearPass.Index
namespace NearPass.Table
open Interval NearRim Band Index
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board} {n : Name}
set_option maxHeartbeats 1300000
open Name


theorem State.third (s : Size a c) (law : ThirdLaw a c) (v : State a c n P)
    (x : P (3*a-1)) (o : ¬P (3*a))
    (h : P (3*a-3) ↔ ¬P (3*a-2)) : Index.Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset
  let i := if (flags n).z then 3*a-2 else 3*a-3
  have e : i=3*a-2 ∧ P (3*a-3) ∧ ¬P (3*a-2) ∨ i=3*a-3 ∧ ¬P (3*a-3) ∧ P (3*a-2) := by
    unfold i;split
    · have m := v.pin.1.mpr (by assumption);exact .inl ⟨rfl,m,h.mp m⟩
    have m : ¬P (3*a-3) := fun p=>(by assumption : ¬(flags n).z) (v.pin.1.mp p)
    exact .inr ⟨rfl,m,Classical.byContradiction (fun b=>m (h.mpr b))⟩
  apply Index.third s law v.toFrame (fun _ j t=>v.prefixC _ j (by omega))
    (v.prefixC _ (by omega) (by omega)) (v.prefixC _ (by omega) (by omega))
    (h:=i) (by unfold k;omega) (by omega) _ o
  intro z j t
  have := s.offset;unfold k at j
  by_cases r : z<3*a-3
  · exact iff_of_true (v.prefixC _ (by omega) r) (by omega)
  rcases (show z=3*a-3 ∨ z=3*a-2 ∨ z=3*a-1 by omega) with rfl|rfl|rfl
  · rw [h];rcases e with e|e <;> simp [e.1,e.2.2] <;> omega
  · rcases e with e|e <;> simp [e.1,e.2.2] <;> omega
  exact iff_of_true x (by omega)

end
end NearPass.Table
