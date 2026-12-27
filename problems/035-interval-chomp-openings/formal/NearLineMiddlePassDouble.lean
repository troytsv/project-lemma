import NearLineMiddlePassChipJoin
import NearLineMiddleSwitchSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Deck (a c i : Nat) (P : Board) : Prop extends Core a c i P where
  blank : ¬P (3*a-3)
  noneY : ¬P (3*a-2)
  origin : ¬P (3*a)
  pin : ¬P (3*a+(c-2))
  tip : i=a-4 → ¬P (4*a-5)
  roof : ∀ z, P z → z<4*a

structure Double (a c i l r : Nat) (P : Board) : Prop extends Deck a c i P where
  low : 0<l
  sep : l<r
  high : r<c-2
  mask : ∀ z, 3*a≤z → z<3*a+(c-2) → (P z ↔ 3*a<z ∧ z≠3*a+l ∧ z≠3*a+r)

def Special (c l r : Nat) := Inner c r ∧ (l%2=1 ∨ r=l+1)

def DoubleLaw (a c : Nat) := ∀ {i l r P}, Double a c i l r P → ¬Special c l r →
  ¬P (3*a-1) → Loss a c off P

theorem Deck.collapse (s : Size a c) (f : Deck a c i P)
    (l : 3*a-1≤x) (r : x<3*a+(c-2)) :
    Deck a c i (cut a c P x) := by
  have := s.width;have := s.offset;have := f.hi
  refine ⟨⟨f.toFrame.keep (by omega),f.lo,f.hi,f.odd,
    fun _ l t=>survives (f.fullB _ l t) (by omega) (by omega),
    fun _ l t=>⟨fun p=>(f.fullC _ l t).mp p.1,
      fun h=>survives ((f.fullC _ l t).mpr h) (by omega) (by omega)⟩,
    fun _ l t y=>survives (f.fullD _ l t y) (by omega) (by omega)⟩,
    fun p=>f.blank p.1,fun p=>f.noneY p.1,fun p=>f.origin p.1,fun p=>f.pin p.1,
    fun e p=>f.tip e p.1,fun _ p=>f.roof _ p.1⟩

theorem Double.last (s : Size a c) (f : Double a c i l r P) :
    Double a c i l r (cut a c P (3*a-1)) := by
  have := s.width;have := s.offset
  refine ⟨f.collapse s (by omega) (by omega),f.low,f.sep,f.high,?_⟩
  intro z j t;rw [cut,f.mask _ j t];exact and_iff_left (by unfold D;omega)

theorem Chip.deck (f : Chip a c i 4 t false P) : Deck a c i P :=
  ⟨f.toCore,f.stamp.not .z rfl,f.stamp.not .y rfl,f.stamp.not .o rfl,f.stamp.not .p rfl,
    fun e p=>Bool.false_ne_true ((f.top e).mp p),f.limit⟩

theorem Chip.double (s : Size a c) (f : Chip a c i 4 t false P) (j : 0<x) (u : x<c-2)
    (n : t≠x) : Double a c i (min t x) (max t x) (cut a c P (3*a+x)) := by
  have := s.offset;have := s.width;have := f.pos;have := f.edge
  refine ⟨f.deck.collapse s (by omega) (by omega),by omega,by omega,by omega,?_⟩
  intro z l r
  by_cases e : z=3*a
  · exact iff_of_false (fun p=>f.deck.origin (e ▸ p.1)) (by omega)
  rw [cut,f.gap _ (by omega) r];unfold D;omega


end
end NearPass.Index
