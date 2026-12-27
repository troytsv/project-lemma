import TinyEightRoofPolicy
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t r e h s : Nat} {P Q:Board}
def fuel (a g:Nat) (P:Board) := Jet.digits P (2*a-g) g
def window (a y:Nat) (P:Board) :=
  2^y * Jet.digits P (3*a-7+y) (7-y) + Jet.digits P (2*a) y
def wet (a y:Nat) (P:Board) := Jet.digits P (3*a) y
def tick (a g y:Nat) (P:Board) := fuel a g P + wet a y P

def allowed (g y i t:Nat) :=
  Jet.every (fun j=> decide (j<y) || i.testBit j) (10-2*g) &&
  Jet.every (fun j=> (min (2^g-1) t).testBit j || decide (i<2^(max y (7-g+j)))) g &&
  Jet.every (fun j=> i.testBit j || decide (t-(2^g-1)<2^j)) y

structure Start (a g y:Nat) (P:Board) : Prop where
  lo:31≤a
  mode:g=3 ∨ g=4
  range:y=1 ∨ y=3 ∨ y=5
  front:Front a 8 allPts 0 P
  full:∀ x,x<2*a-g → P x
  alive:∀ i,7≤i→i<a-(2*g-3)→P (2*a+i)

theorem allOK {f:Nat→Bool} (p:∀ i,i<n→f i) : Jet.every f n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Jet.every,Bool.and_eq_true]
    exact ⟨p _ (by omega),ih (fun i h=>p i (by omega))⟩

theorem noHigh (m:Nat) (p:∀ j,i≤j → j<k → ¬m.testBit j) (s:m<2^k) : m<2^i:=by
  apply Nat.lt_pow_two_of_testBit
  intro j l
  by_cases h:j<k
  · exact Bool.eq_false_iff.mpr (p j l h)
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s (Nat.pow_le_pow_right (by decide) (by omega)))

namespace Start
variable (b:Start a g y P)
include b
theorem windowLt : window a y P<128:= by
  have t:=b.range
  have p:=Jet.width P (2*a) y
  have q:=Jet.width P (3*a-7+y) (7-y)
  unfold window;rcases t with rfl|rfl|rfl <;>omega

theorem windowBit (l:i<7) :
    (window a y P).testBit i ↔ (if i<y then P (2*a+i) else P (3*a-7+i)):=by
  have t:=b.range
  rw [window,Nat.testBit_two_pow_mul_add _ (Jet.width _ _ _)]
  split
  · exact Jet.digBit _ _ (by omega)
  rw [Jet.digBit _ _ (by omega),show 3*a-7+y+(i-y)=3*a-7+i by omega]

omit b in theorem tickLt : tick a g y P<2^g+2^y-1 := by
  have v:=Jet.width P (3*a) y
  have p:=Jet.width P (2*a-g) g
  unfold tick fuel wet;omega

theorem both : wet a y P=0 ∨ fuel a g P=2^g-1 := by
  by_cases t:wet a y P=0
  · exact .inl t
  obtain ⟨j,l,p⟩:∃ j,j<y ∧ P (3*a+j):=by
    apply Classical.byContradiction;intro h
    have e:wet a y P<2^0:=noHigh _ (fun j _ l q=>h ⟨j,l,(Jet.digBit _ _ l).mp q⟩)
      (Jet.width _ _ _)
    omega
  have:=b.lo;have:=b.mode;have:=b.range
  exact .inr (Jet.digFull (fun i u=>b.front.2.2 _ p _ trivial (by unfold D;omega)))

theorem count : min (2^g-1) (tick a g y P)=fuel a g P ∧
    tick a g y P-(2^g-1)=wet a y P:=by
  have r:=b.both
  have p:fuel a g P<2^g:=Jet.width _ _ _
  unfold tick;omega

theorem permit : allowed g y (window a y P) (tick a g y P):=by
  unfold allowed
  rw [b.count.1,b.count.2,Bool.and_eq_true,Bool.and_eq_true]
  have l:=b.lo;have g0:=b.mode;have y0:=b.range
  refine ⟨⟨allOK ?_,allOK ?_⟩,allOK ?_⟩
  · intro j q
    rw [Bool.or_eq_true,decide_eq_true_eq,b.windowBit (by omega)]
    by_cases t:j<y
    · exact .inl t
    right
    rw [ite_eq_right t,show 3*a-7+j=2*a+(a-7+j) by omega]
    exact b.alive _ (by omega) (by omega)
  · intro j q
    rw [Bool.or_eq_true,decide_eq_true_eq,fuel,Jet.digBit _ _ q]
    by_cases t:P (2*a-g+j)
    · exact .inl t
    right
    refine noHigh _ ?_ (show window a y P<2^7 from b.windowLt)
    intro k u h act
    rw [b.windowBit h] at act
    split at act
    · rename_i p
      omega
    exact t (b.front.2.2 _ act _ trivial (by unfold D;omega))
  intro j q
  rw [Bool.or_eq_true,decide_eq_true_eq,b.windowBit (by omega),ite_eq_left q]
  by_cases t:P (2*a+j)
  · exact .inl t
  right
  refine noHigh _ ?_ (show wet a y P<2^y from Jet.width _ _ _)
  intro k u h act
  exact t (b.front.2.2 _ ((Jet.digBit _ _ h).mp act) _ trivial (by unfold D;omega))
end Start
end
end Interval.Eight.Roof
