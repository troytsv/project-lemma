import DuoPassFinal
import CrestPassMidHigh
import FanFifthRowsFork
import CrossRimDone
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

theorem last (s : Bounds a c k m) (i : Nat) (v : Screen.slot m i) (l : 4≤i) :
    Loss a c off (board a c i 2 0 2 (atPt (6*a-1)) nil) :=
  Final.last s (Middle.early s (FanFifth.forkLaw s)) (Middle.high s (FanFifth.forkLaw s)) v l

def Twin (a i : Nat) (P : Board) : Prop :=
   ∀ r,2≤r → r<i → r%2=0 → (P (5*a+r) ↔ P (5*a+r+1))

structure Base (a c k m i : Nat) (P : Board) : Prop where
  f : Room a c (4*a+1) P
  il : 2≤i
  iu : i+2≤m
  ie : i%2=0
  head : ∀ z,4*a<z → z<4*a+i → P z
  miss : ¬P (4*a+i)
  mid : P (4*a+m)
  fills : ∀ z,4*a+k+3≤z → z≤4*a+k+(i+1) → P z
  b : P (5*a+1)
  twins : Twin a i P
  cap : ∀ z, P z → z<5*a+i ∨ 6*a-m≤z ∧ z<6*a

structure Field (a c k m i t : Nat) (P : Board) : Prop extends Base a c k m i P where
  lo : 5≤t
  it : i<t
  hi : t<m
  extra : i=2 → ¬P (4*a+3)
  belt : ∀ z,4*a+t≤z → z≤4*a+k+t → P z
  stop : ¬P (4*a+k+(t+1))
  b0 : P (5*a)
  anchor : P (5*a+k+t)
  top : ∀ z, P z → z<5*a+i ∨ z=5*a+k+t
  parity : pop P (4*a+1) (5*a)%2=1

structure Round (a c k m i : Nat) (P : Board) : Prop extends Base a c k m i P where
  lt : 4≤i
  top : ∀ z,P z → z<5*a+i
  b0 : ¬P (5*a)
  parity : pop P (4*a+1) (5*a)%2=0
  sweep : pop P (4*a+k+2) (5*a-1)%2=0

def GapLaw (a c k m : Nat) : Prop :=
  ∀ {P : Board} {i j : Nat}, Room a c (3*a) P → 4≤i → i≤j → j≤m → i%2=0 →
    (∀ z,z≤a → (P (3*a+z) ↔ z≠j)) → (∀ z,4*a<z → z<4*a+i → P z) →
    ¬P (4*a+i) →
    (∀ z,P z → z<4*a+j ∨ (4*a+k+j<z ∧ z≤5*a) ∨ (5*a+2≤z ∧ z<5*a+i)) →
    pop P (4*a+1) (4*a+j)%2=1 → pop P (4*a+k+j+1) (5*a+1)%2=1 →
    pop P (5*a+2) (5*a+i)%2=0 → Loss a c off P

theorem Base.first (h : Base a c k m i P) : P (4*a+1) :=
  h.head _ (by omega) (by have :=h.il;omega)

theorem Base.room (h : Base a c k m i P) : Room a c (3*a) P :=
  ⟨h.f.toReady,fun z l u=>h.f.haveAt z l (by omega)⟩

theorem Base.low (h : Base a c k m i P) : Land a c k m (clip (5*a+2) P) where
  f := ⟨⟨⟨fun _ p=>h.f.ok.1 _ p.1,fun _ q _ p v w=>⟨h.f.ok.2 _ q.1 _ p v w,by have :=q.2;omega⟩⟩,
    fun _ l u=>⟨h.f.gen _ l u,by omega⟩⟩,fun _ l u=>⟨h.f.haveAt _ l u,by omega⟩⟩
  top _ p _ := by have :=p.2;omega

theorem Base.lift (_h : Base a c k m i P) (z : Answer a c (clip (5*a+2) P) x y)
    (guard : ∀ b, P b → 5*a+2≤b → D a c x b ∨ D a c y b) : Answer a c P x y := by
  refine ⟨z.1.1,⟨z.2.1.1.1,z.2.1.2⟩,?_⟩
  have eq : duo a c P x y=duo a c (clip (5*a+2) P) x y := by
    funext t;apply propext
    refine ⟨fun p=>⟨⟨⟨p.1.1,?_⟩,p.1.2⟩,p.2⟩,fun p=>⟨⟨p.1.1.1,p.1.2⟩,p.2⟩⟩
    exact Nat.lt_of_not_ge fun l=>(guard _ p.1.1 l).elim p.1.2 p.2
  rw [eq];exact z.2.2

#print axioms last
end
end Screen.DuoPass.Film
