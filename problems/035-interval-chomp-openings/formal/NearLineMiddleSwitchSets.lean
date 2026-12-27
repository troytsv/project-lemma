import NearLineMiddleSwitchThirdSpec
import NearLineMiddleSwitchLines
import NearLineMiddleAnchorExtTwo
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet
open Anchor.Spine


def Full (a c : Nat) (P : Board) :=
  ∀ z, 2*a+k a c≤z → z<3*a → P z → ∀ i,c-3≤i → i<a → P (a+i)

theorem Full.keep (s : Size a c) (g : Full a c P)
    (v : ∀ z,a+(c-3)≤z → z<2*a → (duo a c P x y z ↔ P z)) : Full a c (duo a c P x y) := by
  have := s.width; have := s.offset
  exact fun z l r p i d h => (v _ (by omega) (by omega)).mpr (g z l r p.1.1 i d h)

theorem Full.either (g : Full a c P) :
    (∀ i,c-3≤i → i<a → P (a+i)) ∨ Anchor.far a c P=0 := by
  by_cases e : ∀ i,c-3≤i → i<a → P (a+i)
  · exact .inl e
  exact .inr (pop0 (fun z l r p=>e (g _ l r p)))

structure One (a c h : Nat) (P : Board) extends Frame a c P where
  low : 1≤h
  top : h≤c-3
  odd : h%2=1
  stock : Stock a c P
  prefixB : ∀ i, i<h → P (a+i)
  lowC : ∀ i, i<k a c → (P (2*a+i) ↔ i<h)
  highC : ∀ i, i<c-1 → P (2*a+k a c+i) → h≤i ∧
    ∀ j, j<c-2 → ¬P (a+j) → j≤i
  evenC : far a c P%2=0
  roof : ∀ i, P i → i<3*a+h
  shifted : pairs P (a+h) (a+(c-3))
  domino : Trace P (3*a) (3*a+h) 3
  full : Full a c P

structure Dual (a c y r : Nat) (P : Board) extends Frame a c P where
  low : 2≤r
  le : r≤y
  top : y<c-2
  even : y%2=0
  evenR : r%2=0
  stock : Stock a c P
  prefixB : ∀ i, i<r → P (a+i)
  lowC : ∀ i, i<k a c → (P (2*a+i) ↔ i<r)
  highC : ∀ i, i<c-1 → P (2*a+k a c+i) → ∀ j, j<c-2 → ¬P (a+j) → j≤i
  evenC : far a c P%2=0
  roof : ∀ i, P i → i<3*a+r
  gap : ¬P (a+y)
  first : ¬P (a+r)
  aligned : pairs P (a+2) (a+(y-2))
  pre : P (a+(y-2)) ∧ P (a+(y-1))
  shifted : pairs P (a+(y+1)) (a+(c-3))
  strip : ∃ t, ((r<y ∧ t=r) ∨ (r=y ∧ (t=y-2 ∨ (3≤y ∧ t=y-3)) ∧ P (3*a+t))) ∧
    Trace P (3*a) (3*a+t) 2 ∧ ∀ z, 3*a+t<z → z<3*a+r → ¬ P z
  full : Full a c P

def Forms (a c : Nat) (P : Board) :=
  (∃ h, One a c h P) ∨ (∃ y r, Dual a c y r P) ∨ ∃ h y r,Third a c h y r P

theorem One.toPacket (f : One a c h P) : Packet a c h P :=
  ⟨f.toFrame,f.stock,f.prefixB,f.lowC,fun i b p => (f.highC i b p).2,f.evenC,f.roof,
    fun i b p => (f.highC i b p).1⟩

theorem Dual.toPacket (f : Dual a c y r P) : Packet a c r P :=
  ⟨f.toFrame,f.stock,f.prefixB,f.lowC,f.highC,f.evenC,f.roof,
    fun i b p => f.highC i b p r (Nat.lt_of_le_of_lt f.le f.top) f.first⟩


#print axioms Full.keep
end
end NearPass.Switch
