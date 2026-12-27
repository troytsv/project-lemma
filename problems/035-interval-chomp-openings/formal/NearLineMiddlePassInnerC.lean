import NearLineMiddlePassSpurSpec
import NearLineMiddlePassDoubleNear
import NearLineMiddleFringeFinish
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500



structure InnerC (a c l : Nat) (P : Board) : Prop extends Frame a c P where
  lo : 3≤l
  odd : l%2=1
  hi : l≤c-7
  row : ∀ z, a≤z → z<2*a → P z
  left : ∀ z, 2*a≤z → z<2*a+k a c → (P z ↔ z≠2*a+l)
  zero : P (2*a+k a c)
  gap : ∀ z, 3*a-4≤z → z<3*a → ¬P z
  tail : pop P (2*a+k a c) (3*a-1)%2=0
  empty : ¬P (3*a)
  strip : pairs P (3*a+2) (3*a+(l-1))
  limit : ∀ z, P z → z<3*a+(l-1) ∨ 3*a+k a c+l≤z ∧ z<4*a-4

structure EvenC (a c l : Nat) (P : Board) : Prop extends InnerC a c l P where
  first : ¬P (3*a+1)
  even : pop P (3*a+k a c+l) (4*a-4)%2=0

structure OddC (a c l h : Nat) (P : Board) : Prop extends InnerC a c l P where
  near : l<h
  top : h≤c-6
  even : h%2=0
  head : ∀ z, 2*a+k a c≤z → z<2*a+k a c+h → P z
  rest : pairs P (2*a+k a c+h) (3*a-5)
  stop : ¬P (3*a-5)
  lower : ∀ z, 3*a<z → z<3*a+(l-1) → P z
  upper : ∀ z, 3*a+k a c+l≤z → (P z ↔ z<3*a+k a c+h)

def EvenCLaw (a c : Nat) := ∀ {P l}, EvenC a c l P → Loss a c off P

theorem InnerC.prefixC (s : Size a c) (u : InnerC a c l P) (b : i≤k a c) :
    T a P i = if l<i then i-1 else i := by
  have := s.width;have := s.offset
  split
  · have m:= Spine.missingCount (P:=P) (l:=2*a) (r:=2*a+i) (i:=2*a+l)
      (by omega) (by omega) (by intro z d h;exact u.left _ d (by omega))
    unfold T;omega
  unfold T;rw [popfull (by intro z j t;exact (u.left _ j (by omega)).mpr (by omega))];omega

theorem InnerC.small (s : Size a c) (u : InnerC a c l P) :
    U a P (c-2)%2=0 := by
  have := s.width;have := s.offset;have := s.even
  unfold U;rw [popfull (fun _ b d=>u.row _ b (by omega))];omega

theorem InnerC.free (s : Size a c) (u : InnerC a c l P) : AFree a c P := by
  have :=s.width;have :=s.offset
  exact LowC.lowQuiet s (lowLaw s) (Table.highRule s) u.toFrame
    (u.row _ (by omega) (by omega)) (fun _=>u.row _ (by omega) (by omega)) (u.small s)

theorem InnerC.reduced (s : Size a c) (u : InnerC a c l P) :
    Ledge a c l (fun z=>P z ∧ (z<2*a+k a c ∨ 3*a≤z ∧ z<3*a+(l-1))) := by
  have := s.width;have := s.offset;have := s.even;have := u.lo;have := u.hi;have := u.odd
  have ke : k a c=a+1-c := rfl
  refine ⟨⟨⟨fun _ p=>u.field.1 _ p.1,by intro z l;omega,?_⟩,
    fun _ l h=>⟨u.base _ l h,by omega⟩⟩,u.lo,u.odd,u.hi,
    fun _ j h=>⟨u.row _ j h,by omega⟩,fun _ j h=>(and_iff_left (by omega)).trans (u.left _ j h),
    fun p=>by have := p.2;omega,fun _ j h p=>u.gap _ j (by omega) p.1,
    by rw [pop0 (by intro z j h p;have := p.2;omega)],
    fun p=>u.empty p.1,?_,fun _ p=>by have := p.2;omega⟩
  · intro z p x g d
    exact ⟨u.field.2.2 z p.1 x g d,by have :=p.2;unfold D at d;omega⟩
  intro z j h v
  exact (and_iff_left (by omega)).trans ((u.strip _ j h v).trans (and_iff_left (by omega)).symm)

end
end NearPass.Index
