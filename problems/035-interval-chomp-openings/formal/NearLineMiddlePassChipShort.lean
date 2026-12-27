import NearLineMiddlePassChipMoves
import NearLineMiddleSwitchClose
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def Brief (a c : Nat) := ∀ {P}, Frame a c P →
  (∀ z, a≤z → z<2*a → (P z ↔ z≠a+(c-1))) →
  (∀ z, 2*a≤z → z<3*a → (P z ↔ z<2*a+(c-1) ∧ z≠2*a+(c-3))) →
  (∀ z, 3*a≤z → (P z ↔ 3*a<z ∧ z<3*a+(c-4))) → Loss a c off P

theorem Chip.shortEnd {tip : Bool} (s : Size a c) (br : Brief a c)
    (f : Chip a c i n (c-4) tip P) (g : ¬P (3*a)) :
    Quiet a c P (2*a+(c-3)) := by
  have := s.width;have := s.offset
  let Q := duo a c P (2*a+(c-3)) (a+(c-1))
  apply refute (y:=a+(c-1))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    br (P:=Q) (duoFrame f.toFrame (by omega) (by omega)) ?_ ?_ ?_⟩
  · intro z j h;unfold Q;rw [duoEq,and_iff_right (f.fullB _ j h)];unfold D;omega
  · intro z j h;unfold Q;rw [duoEq];unfold D
    exact ⟨by rintro ⟨_,_⟩;omega,fun p=>⟨f.before s j (by omega),by omega⟩⟩
  intro z j;unfold Q;rw [duoEq];unfold D
  constructor
  · rintro ⟨p,r⟩
    have : z≠3*a := fun e=>g (e ▸ p)
    have : z≠3*a+(c-4) := fun e=>(f.gap _ (by omega) (by omega)).mp (e ▸ p) rfl
    omega
  intro p;exact ⟨(f.gap _ (by omega) (by omega)).mpr (by omega),by omega⟩

theorem lone (s : Size a c) (el : EarlyLaw a c) (br : Brief a c)
    (fr : FringeLaw a c) (dl : DoubleLaw a c) :
    ChipLaw a c i 4 t false := by
  have := s.width;have := s.offset;have := s.even
  intro P f
  have d := f.deck
  refine f.complete s el rfl (fun p=>False.elim (d.blank p)) (fun p=>False.elim (d.origin p))
    (fun p=>False.elim (p (f.stamp.has .x rfl))) ?_ ?_
    (exactEnds s (fun w=>d.blank w.1) (fun w=>d.noneY w.1) (f.xPair s d.origin) (fun w=>d.origin w.1))
    (fun _ l h=>f.dMoves s (Switch.law s) dl l h) (fun e=>False.elim (Bool.false_ne_true e))
  · intro _
    by_cases e : i=a-4
    · subst i;exact thirdSingle s f
    exact refute (f.pen s (pen s) (by omega : 1<c-3) rfl d.blank (by omega))
  intro l e
  by_cases u : t=c-4
  · subst t
    rw [show c-4+1=c-3 by omega]
    exact f.shortEnd s br d.origin
  by_cases v : i=a-4 ∧ t≤c-8
  · have q:= v.1;subst i;exact intoFringe s fr f v.2 e
  exact refute (f.pen s (pen s) (by omega) (by omega) d.blank (by unfold k;omega))

#print axioms lone

end
end NearPass.Index
