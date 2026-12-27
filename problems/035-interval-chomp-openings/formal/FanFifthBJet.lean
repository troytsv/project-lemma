import FanFifthBPlay
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

variable {t g z : Nat}
structure Jet (a c k m t g : Nat) (P : Board) : Prop extends Dock a c k m t P where
  ok : okay k m t
  e : g=a ∨ g=a-1
  q : ∀ i,i≤a → (P (3*a+i) ↔ face k m g t i)
  slim : t≠0 → ∀ z,P z → z<4*a+m

theorem Jet.low (s : Bounds a c k m) (b : Jet a c k m t g P) (x) (l:x≤3*a) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have e:=b.e
  by_cases d:t=k-1
  case neg => exact Narrow.allLow s b.f b.q0 b.q1 (b.mid _ (by omega) (by omega) (by omega)) x l
  by_cases l' : x≤2*a+k ∨ x=3*a
  · exact Narrow.lowD s b.f b.q0 b.q1 x l'
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k≤x)
  have h (j) (v:j<i) : P (3*a+j) := (b.q _ (by omega)).mpr (by unfold face;omega)
  exact ((CoastPass.pairD s.toSize s.e b.f (by omega) (by omega) h).flip (by unfold D;omega)).reject

theorem Jet.short (s : Bounds a c k m) (b : Jet a c k m t g P)
    (l : 2≤z) (u : z≤m-2) (h : z=3 ∨ z%2=0) :
    Answer a c P (3*a+z) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have e:=b.e;have w:=b.ok;unfold okay at w
  refine ⟨(b.q _ (by omega)).mpr (by unfold face;omega),
    ⟨b.q1,by unfold D;omega⟩,Spin.board s b.ok e l u h (holdDuo s b.f (by omega) (by omega)) ?_ ?_⟩
  · intro i v;rw [duo_eq,b.q _ v];apply and_congr_right;intro _;unfold Gone D;omega
  intro y p;have :=b.top _ p.1.1
  rw [duo_eq] at p;have :=p.2;unfold Gone D at this;omega

theorem Jet.pin (s : Bounds a c k m) (b : Jet a c k m t g P)
    (u : x≤4*a) (l : 3*a+1<x) (p : P x) (w : 3*a+(2*a-1-g)≠x)
    (v : stop k m j) (h:j≤m) (c1 : ∀ z,P z → 4*a<z → (¬D a c x z ↔ z<4*a+j)) :
    Answer a c P x (3*a+(2*a-1-g)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have e:=b.e
  have o:=b.ok;unfold okay at o
  have h1 : 2*a-1-g=a ∨ 2*a-1-g=a-1 := by omega
  have p' : P (3*a+(2*a-1-g)) := (b.q _ (by omega)).mpr (by unfold face;omega)
  apply b.toDock.settle s l u p (by omega) (by omega) p' (Ne.symm w) (by omega) _ v h
  · intro z r l;have :=b.top _ r
    unfold Gone;rw [not_or];exact (and_iff_left (by unfold D;omega)).trans (c1 _ r l)
  rw [duo_eq,duo_eq,show 4*a=3*a+a by omega, Nat.add_assoc (3*a) k,
      b.q _ (by omega),b.q _ (by omega)]
  unfold face Gone D;omega

end Ends
end
end Screen.DuoPass.FanFifth
