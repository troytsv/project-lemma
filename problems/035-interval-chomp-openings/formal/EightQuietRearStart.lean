import EightQuietRearPlay
namespace Interval.Eight.Rear
noncomputable section
open Quiet
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K : Nat} {P Q:Board} {B:Data} {J:Mark}

def packet (h:Nat) := (2^40-1) ||| (h<<<40) ||| ((2^6-1)<<<48)

theorem packet_bits : ∀ (h:Fin 256) (i:Fin 54), (packet h.val).testBit i.val ↔
    i.val<40 ∨ 48≤i.val ∨ h.val.testBit (i.val-40) := by decide +kernel

theorem unpack (lo:31≤a) (full:∀ x,x<a+14→P x) (frozen:∀ i,7≤i→i<14→P (2*a+i)) (b:i<54) :
    (packet (Jet.digits P (2*a-1) 8)).testBit i ↔ P (seat a i) := by
  have bits:=packet_bits ⟨_,show Jet.digits P (2*a-1) 8<256 from Jet.width _ _ _⟩ ⟨i,b⟩
  dsimp only at bits
  rw [bits]
  by_cases p:i<40
  · exact iff_of_true (Or.inl p) (full _ (by unfold seat;(repeat' split) <;>omega))
  by_cases r:48≤i
  · rw [show seat a i=2*a+(i-41) by unfold seat;(repeat' split) <;>omega]
    exact iff_of_true (Or.inr (Or.inl r)) (frozen _ (by omega) (by omega))
  rw [or_iff_right p,or_iff_right r,Jet.digBit _ _ (show i-40<8 by omega)]
  rw [show seat a i=2*a-1+(i-40) by unfold seat;(repeat' split) <;>omega]

theorem init (lo:31≤a) (o:a%2=1) (full:∀ x,x<a+14→P x)
    (frozen:∀ i,7≤i→i<14→P (2*a+i)) (l:6≤y) (r:y<14) :
    Seen a (cut a 8 P y) (beginAt y (Jet.digits P (2*a-1) 8)) := by
  have e:Act a (13+y) y := by unfold Act seat;(repeat' split) <;> omega
  let h:=Jet.digits P (2*a-1) 8
  change Seen _ _ (strike (packet h) _)
  constructor
  · intro i b
    rw [slotCut lo (by omega) e b,unpack lo full frozen b];rfl
  · rw [coreCut (by omega),ite_eq_right (by omega)]
    have u : (packet h).testBit 54=false :=
      (by decide +kernel: ∀ m:Fin 256,(packet m.val).testBit 54=false) ⟨h,Jet.width _ _ _⟩
    rw [u,popfull (by intro z v b;exact ⟨full _ (by omega),by unfold D;omega⟩)]
    simp;omega
  rintro x ⟨_,p⟩;unfold D at p;omega

#print axioms init
end
end Interval.Eight.Rear

