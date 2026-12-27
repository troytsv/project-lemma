import ArchGateWin
import Transport
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

structure Data (a c k n : Nat) : Prop extends Size a c k n where
  no : n%2=1
  width : 2*n+1≤k

theorem Data.ranges (s : Data a c k n) :
    n+1=c ∧ c+k=a ∧ 7≤n ∧ 2*n+1≤k ∧ k%2=1 ∧ n%2=1 ∧
    lo a k=4*a+k+1 ∧ hi a=5*a-1 := by
  obtain ⟨⟨l,r,b,_,t⟩,o,u⟩:=s
  unfold lo hi;omega

abbrev Floor (a c k : Nat) (P : Pos) := Room a c (lo a k) P
theorem floorStep (s : Data a c k n) (h : Floor a c k P) (l : lo a k≤x) :
    Floor a c k (cut a c P x) :=
  ⟨h.toReady.keep s.toSize (by have :=s.ranges;omega),
    fun i b d=>⟨h.haveAt _ b d,by unfold D;omega⟩⟩

theorem quiet (s : Data a c k n) (h : Floor a c k P) (q : ¬key a k P)
    (p : x<lo a k) : ¬goodAt a c off P x := by
  have :=s.ranges
  exact fun w=>q ((through s.toSize s.no (by omega) h (by omega) (by omega)).mp w).2

theorem noise (s : Data a c k n) (h : Floor a c k P) (q : key a k P) :
    goodAt a c off P (4*a) := by
  have :=s.ranges
  exact (through s.toSize s.no (by omega) h (by omega) (by omega)).mpr ⟨rfl,q⟩

def left (a k : Nat) (P : Pos) := v a k P + bit P (hi a)
def mid (a k : Nat) (P : Pos) := pop P (hi a+1) (lo a k+a)
def late (a k : Nat) (P : Pos) := ∃ i, First a k P i ∧ v a k P%2≠i%2

theorem leftCount (s : Data a c k n) : left a k P=pop P (lo a k) (hi a+1) := by
  have :=s.ranges
  rw [left,v,pop,ite_eq_left (by omega)]

structure Bare (a c k : Nat) (P : Pos) : Prop extends Room a c (lo a k) P where
  bound : ∀ x, P x → x<hi a+a

def base (a k : Nat) (P : Pos) :=
  (mid a k P%2=0 ∧ left a k P%2=0 ∧ w a k P%2=0) ∨
  (mid a k P%2=1 ∧
    ((P (hi a) ∧ v a k P%2=0 ∧ w a k P%2=0) ∨
     (¬P (hi a) ∧ w a k P%2=1 ∧ late a k P)))

theorem base.quiet (h : base a k P) : ¬key a k P := by
  unfold base left at h
  rintro ⟨_,(⟨p,f,w⟩|⟨p,f,i,t,d⟩)⟩
  · rw [bit0 p] at h
    have : ¬P (hi a):=p
    rcases h with q|⟨_,(⟨t,_⟩|q)⟩
    · omega
    · exact p t
    · omega
  rcases h with q|⟨_,(q|⟨t,_⟩)⟩
  · omega
  · omega
  exact t p

theorem base.unfold (h : base a k P) :
    (mid a k P%2=0 ∧ left a k P%2=0 ∧ w a k P%2=0) ∨
    (mid a k P%2=1 ∧ P (hi a) ∧ left a k P%2=1 ∧ w a k P%2=0) ∨
    (mid a k P%2=1 ∧ ¬P (hi a) ∧ w a k P%2=1 ∧ late a k P) := by
  rcases h with q|⟨e,(⟨p,f,t⟩|q)⟩
  · exact .inl q
  · exact .inr (.inl ⟨e,p,by rw [left,bit1 p];omega,t⟩)
  exact .inr (.inr ⟨e,q⟩)
#print axioms quiet
#print axioms base.quiet
end Span
end
end Current.Wide.Arch

