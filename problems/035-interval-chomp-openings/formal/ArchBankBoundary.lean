import ArchBankChain
import ArchQuayLine
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Bank
open Profile CapeRead Relay Cape
set_option maxHeartbeats 1800000
def checkAt (a c k n : Nat) (x : Nat) :=
  Physical.Board a c x ∧ (x+1<3*a ∨ x=3*a ∨ x=3*a+1 ∨
    x+3=3*a+n ∨ x=3*a+k+1 ∨ x+3=4*a)
def goal (a c k n : Nat) := cut a c (checkAt a c k n) (3*a-2)

theorem reaches (s : Size a c k n) :
    Front a c (Physical.Board a c) (3*a-1) (checkAt a c k n) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  refine ⟨fun _ g=>g.1,fun _ u p=>⟨p,.inl (by omega)⟩,?_⟩
  intro y p x e h
  refine ⟨e,?_⟩
  obtain ⟨_,l⟩:=p
  unfold D at h;omega

theorem real (s : Size a c k n) (t : 2*a≤x) : Physical.Board a c x := by
  have :=s.sum;have :=s.offset;have :=s.big
  refine ⟨by omega,?_⟩
  rw [←Physical.monoid s.region.2.1,Interval.member s.region];omega

theorem after (s : Size a c k n) (t : 2*a≤x) :
    goal a c k n x ↔ x+2<3*a ∨ x=3*a ∨ x=3*a+1 ∨
      x+3=3*a+n ∨ x=3*a+k+1 ∨ x+3=4*a := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  simp only [goal,cut,checkAt,real s t,true_and,D];omega

theorem raised (s : Size a c k n) (t : 2*a≤x)
    (p : x+2<3*a ∨ x=3*a ∨ x=3*a+1 ∨ x+3=3*a+n ∨ x=3*a+k+1 ∨ x+3=4*a) :
    ink (goal a c k n) x=true := inkOn.mpr ((after s t).mpr p)

theorem lowered (s : Size a c k n) (t : 2*a≤x)
    (p : ¬(x+2<3*a ∨ x=3*a ∨ x=3*a+1 ∨ x+3=3*a+n ∨ x=3*a+k+1 ∨ x+3=4*a)) :
    ink (goal a c k n) x=false := offB.mpr (mt (after s t).mp p)

def plain : Joint := ⟨false,true,false,true⟩
def nod : Joint := ⟨false,true,false,false⟩
def litH : Joint := ⟨false,true,true,true⟩
def litQ : Joint := ⟨true,true,false,true⟩
def litB : Joint := ⟨true,true,true,true⟩
def active : Tip := ⟨true,true,false⟩

theorem repeatCore {f : Nat → Joint} (m : Nat) (u : f 1=litB)
    (v : ∀ i, 2≤i → i≤3+2*m → f i=plain) : inside f active m 237=1 := by
  induction m with
  | zero =>
    rw [inside,v 3 (by omega) (by omega),v 2 (by omega) (by omega),u]
    decide +kernel
  | succ m ih =>
    rw [inside,v (3+2*m+2) (by omega) (by omega),v (3+2*m+1) (by omega) (by omega),
        show stride plain plain 237=237 by decide +kernel]
    exact ih fun j l h=>v j l (by omega)

theorem reply (s : Size a c k n) (v : Portable a c k n) :
    goodAt a c off (checkAt a c k n) (3*a-2) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  have y:=frontRoom s.region (by omega : 2*a≤3*a-1) (reaches s)
  refine ⟨y.haveAt _ (by omega) (by omega),v (P:=goal a c k n) (y.toReady.keep s (by omega)) ?_ ?_⟩
  · intro x p;by_cases z:2*a≤x
    · have :=(after s z).mp p;omega
    omega
  intro r m o e
  have b : ∀ i, n<i → i≤n+(0+2*r) → slot a (goal a c k n) i=lit := by
    intro i l h
    simp only [slot,lit,Slot.mk.injEq]
    exact ⟨lowered s (by omega) (by omega),raised s (by omega) (by omega)⟩
  have t : tip a (goal a c k n)=active := by
    simp only [tip,active,Tip.mk.injEq]
    exact ⟨raised s (by omega) (by omega),raised s (by omega) (by omega),lowered s (by omega) (by omega)⟩
  have z : ∀ i, n≤i+1 → i≤n → joint a k (goal a c k n) i=nod := by
    intro i l h
    simp only [joint,nod,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | apply raised s | apply lowered s
    all_goals omega
  have j : joint a k (goal a c k n) (3+2*m+2)=litH := by
    simp only [joint,litH,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | apply raised s | apply lowered s
    all_goals omega
  have d : joint a k (goal a c k n) (3+2*m+1)=litQ := by
    simp only [joint,litQ,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals first | apply raised s | apply lowered s
    all_goals omega
  rw [Quay.blankEnd r b,header,z (3+2*m+4) (by omega) (by omega),z (3+2*m+3) (by omega) (by omega),
      j,d,t,show openAt nod nod litH litQ 3=237 by decide +kernel]
  apply repeatCore
  · simp only [joint,litB,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals apply raised s <;>omega
  intro i l u
  simp only [joint,plain,Joint.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals first | apply raised s | apply lowered s
  all_goals omega
#print axioms reply
end Bank
end
end Current.Wide.Arch

