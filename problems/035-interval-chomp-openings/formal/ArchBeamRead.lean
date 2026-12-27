import ArchBeamTest
import ArchBankRead
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Beam
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
structure Deck (a c k n : Nat) (P : Pos) : Prop extends Room a c (3*a) P where
  limit : ∀ y, P y → y+1<4*a
  q0 : P (3*a)
  first : ∃ j, 2≤j ∧ j≤k ∧ j%2=0 ∧ P (3*a+j) ∧ ∀ i, 1≤i → i<j → ¬P (3*a+i)

def EvenMin (a k : Nat) (P : Pos) (i : Nat) :=
  ∃ j, i≤j ∧ j≤k ∧ j%2=0 ∧ P (3*a+j) ∧ ∀ t, i≤t → t<j → ¬P (3*a+t)

open Classical in
def light (a k : Nat) (P : Pos) (i : Nat) : Bool := decide (EvenMin a k P i)
theorem lightOn : light a k P i=true ↔ EvenMin a k P i := by simp [light]
theorem glow (u : i≤k) (e : Bool) (p : (i+1)%2=e.toNat) :
    light a k P i=(if lowAt a P i then e else light a k P (i+1)) := by
  apply Bool.eq_iff_iff.mpr
  unfold lowAt
  split
  · next g =>
    have q:=inkOn.mp g
    rw [lightOn]
    constructor
    · rintro ⟨j,d,_,l,_,v⟩
      have b : j=i := Nat.le_antisymm (Nat.le_of_not_gt (fun h=>v i (Nat.le_refl _) h q)) d
      subst j
      cases e <;> simp at p ⊢ <;>omega
    intro h
    exact ⟨i,Nat.le_refl _,u,by rw [h] at p;simp at p;omega,q,by intros;omega⟩
  next g =>
    have q:¬P (3*a+i):=mt inkOn.mpr g
    rw [lightOn,lightOn]
    constructor
    · rintro ⟨j,d,l,f,b,v⟩
      have h:i<j:=Nat.lt_of_le_of_ne d (by intro y;subst j;contradiction)
      exact ⟨j,h,l,f,b,fun t u p=>v t (by omega) p⟩
    rintro ⟨j,d,l,f,b,v⟩
    refine ⟨j,by omega,l,f,b,?_⟩
    intro t u r
    by_cases h:t=i
    · rw [h];exact q
    exact v _ (by omega) r

def read (a k : Nat) (P : Pos) (i t : Nat) : Signal :=
  ⟨t,odd (pop P (3*a+i) (3*a+k+1)+pop P (3*a+k+i) (4*a)),light a k P i⟩

theorem seed0 (s : Size a c k n) (P : Pos) : Holds rt0 (read a k P (k+1) 3) := by
  have :=s.sum;have :=s.offset;have :=s.wide
  have w:light a k P (k+1)=false := by
    cases e:light a k P (k+1)
    · rfl
    obtain ⟨_,_,_,_⟩:=lightOn.mp e
    omega
  unfold read
  rw [pop0 (P:=P) (l:=3*a+(k+1)) (r:=3*a+k+1) (by intros;omega),
    pop0 (P:=P) (l:=3*a+k+(k+1)) (r:=4*a) (by intros;omega),w]
  exact (show Holds rt0 ⟨3,false,false⟩ by unfold Holds;decide +kernel)

theorem update (s : Size a c k n) (p : Deck a c k n P) (v : i≤k) (f : Run)
    (e : Bool) (p₀ : (i+1)%2=e.toNat) :
    read a k P i (f t (lowAt a P i) (upperAt a k P i)) =
    move f e (read a k P (i+1) t) (lowAt a P i) (upperAt a k P i) := by
  have :=s.sum;have :=s.offset
  have x : pop P (3*a+k+i) (4*a)=(ink P (3*a+k+i)).toNat+pop P (3*a+k+(i+1)) (4*a) := by
    rw [inkNat,← Nat.add_assoc (3*a+k) i 1]
    by_cases l:3*a+k+i<4*a
    · exact popFront P l
    rw [pop0 (by intros;omega),bit0 (by intro w;have :=p.limit _ w;omega),
        pop0 (by intros;omega)]
  unfold read move
  rw [glow v e p₀]
  unfold lowAt upperAt
  simp only
  rw [popFront P (by omega : 3*a+i<3*a+k+1), x, ← inkNat, Bank.parity,Nat.add_assoc (3*a) i 1]

theorem fold {f : Run} {l r : Box} {e d : Bool}
    (z : Pass f e d l r) (s : Size a c k n) (p : Deck a c k n P) (v : i≤k)
    (w : Holds l (read a k P (i+1) t)) (hi : d=true → n≤i) (g : (i+1)%2=e.toNat) :
    Holds r (read a k P i (f t (lowAt a P i) (upperAt a k P i))) := by
  have :=s.sum;have :=s.offset;have :=s.big
  rw [update s p v f e g]
  refine z _ w _ _ (fun h=>?_)
  have :=hi h
  exact offB.mpr fun b=>by have :=p.limit _ b;omega
#print axioms fold
end Beam
end
end Current.Wide.Arch

