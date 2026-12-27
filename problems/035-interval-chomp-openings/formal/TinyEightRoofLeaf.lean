import TinyEightRoofStock
import EightQuietVSpec
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t b r e h s : Nat} {P Q:Board}
structure Basic (a g:Nat) : Prop where
  read : ∀ {P}, Front a 8 allPts 0 P → (∀ z,z<a→P z) → (∀ z,P z→z<2*a+5) →
    (Loss a 8 (Regular.mark a g) P ↔
      let w:=Jet.digits P (2*a) 5
      Little.read g w (Jet.digits P a (Little.width w)) (pop P (a+Little.width w) (2*a-7))
       (Jet.digits P (2*a-7) 7))
  attack : ∀ {P:Board}, Front a 8 allPts 0 P → (∀ z,z<a→P z) → (∀ z,P z→z<2*a+5) →
    ∀ y,y<12 → (Loss a 8 (Regular.mark a g) (cut a 8 P y) ↔
    Little.target g y (Jet.digits P (2*a) 5) (Jet.digits P a 12) (Jet.digits P (2*a-7) 7))

def finish (g m e:Nat) : Bool :=
  if v m=0 then (Tower.table g (classOf m e)).testBit (base m)
  else
    let d:=Little.width (v m)
    (Little.code g (v m) (u m%2^d) (ct m d 12+(if e=0 then 2 else 3))).testBit (nHi m)

theorem View.digits (lo:31≤a) (b:View a P m) (l:j≤12) :
    Jet.digits P a j=u m%2^j := by
  apply Nat.eq_of_testBit_eq;intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases h:k<j
  · rw [decide_eq_true h,Bool.true_and]
    exact Bool.eq_iff_iff.mpr ((Jet.digBit _ _ h).trans (b.lowBits lo (by omega)).symm)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Jet.width _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [h]

theorem close (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (b:View a P m) (h:Hole a P e) (u0:m<2^31) :
    Loss a 8 (Regular.mark a g) P ↔ finish g m e := by
  unfold finish
  split
  · rename_i d;exact Tower.loss lo o hg (b.tower lo u0 d) (b.shape lo o h)
  rename_i d
  have bnd:∀ v:Fin 32,Little.width v≤12:=by decide +kernel
  have l:Little.width (v m)≤12:=bnd ⟨v m,Nat.mod_lt _ (by decide)⟩
  rw [c.read b.front (b.all lo d) (b.highCap lo u0),b.vWord lo,b.highWord]
  dsimp only
  rw [b.digits lo l,Rim.popAdd _ (show a+Little.width (v m)≤a+12 by omega) (show a+12≤2*a-7 by omega),
      b.ct lo _ (by decide),h.count lo]
  have eq:∀ p,Little.page (p+(a-19-(if e=0 then 0 else 1)))=Little.page (p+(if e=0 then 2 else 3)) := by
    intro p;unfold Little.page
    by_cases l:e=0 <;> repeat' first|omega|split
  unfold Little.read Little.code
  rw [ite_eq_right d,ite_eq_right d,eq]

end
end Interval.Eight.Roof
