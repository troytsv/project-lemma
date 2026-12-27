import EightQuietVCalc
import EightQuietVDigits
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem mono : ∀ v:Fin 32,∀ w:Fin 32,w.val≤v.val→width w.val≤width v.val := by decide +kernel
theorem State.spread (b:State a v u e n P) (ax:a≤x)
    (nx:x<a+width v ∨ 2*a≤x) (d:w=Jet.digits (cut a 8 P x) (2*a) 5)
    (z:t=Jet.digits (cut a 8 P x) a (width v)) (r:w≤v) :
    State a w (t%2^width w) (e+Rear.tally t (width w) (width v-width w)) n (cut a 8 P x) := by
  have lo:=b.lo;have l:=b.limits
  have vs:=b.vsize
  have k:width w≤width v:=mono ⟨v,vs⟩ ⟨w,by omega⟩ r
  refine ⟨lo,b.front.cutAt (Nat.zero_le _),fun i h=>⟨b.full _ h,by unfold D;omega⟩,
    fun i h=>b.cap _ h.1,d,(trunc k z).symm,?_,?_⟩
  · rw [Rim.popAdd _ (by omega:a+width w≤a+width v) (by omega),
      popEq (Q:=P) (l:=a+width v) (r:=2*a-7) (fun y h g=>by
        rw [cut];apply and_iff_left;unfold D;omega),←b.eeq,Nat.add_comm e]
    congr 1
    have q:Rear.tally t (width w) (width v-width w)=
        pop (cut a 8 P x) (a+width w) (a+width w+(width v-width w)) := by
      apply Rear.tracks
      intro j h;rw [z,Jet.digBit _ _ (by omega),Nat.add_assoc]
    rwa [show a+width w+(width v-width w)=a+width v by omega] at q
  rw [b.neq];symm;apply Jet.digEq
  intro j h;apply and_iff_left;unfold D;omega

theorem State.downV (b:State a v u e n P) (l:j<5) (p:P (2*a+j)) :
    State a (v-2^j) (u%2^width (v-2^j)) (e+Rear.tally u (width (v-2^j)) (width v-width (v-2^j)))
      n (cut a 8 P (2*a+j)) := by
  have lo:=b.lo;have h:=b.limits
  apply b.spread (by omega) (.inr (by omega)) _ _ (Nat.sub_le _ _)
  · rw [b.veq];symm;apply Jet.digDrop l p
    intro t lt;rw [cut];apply and_congr_right;intro _;unfold D;omega
  rw [b.ueq];symm;apply Jet.digEq
  intro t lt;apply and_iff_left;unfold D;omega

theorem State.downU (b:State a v u e n P) (l:i<width v) (p:P (a+i)) :
    State a (v%2^i) ((u-2^i)%2^width (v%2^i))
      (e+Rear.tally (u-2^i) (width (v%2^i)) (width v-width (v%2^i)))
      n (cut a 8 P (a+i)) := by
  have lo:=b.lo;have h:=b.limits
  apply b.spread (by omega) (.inl (by omega)) _ _ (Nat.mod_le ..)
  · rw [b.veq];symm;apply Jet.digMask
    intro t lt;rw [cut];apply and_congr_right;intro _;unfold D;omega
  rw [b.ueq];symm;apply Jet.digDrop l p
  intro t lt;rw [cut];apply and_congr_right;intro _;unfold D;omega

theorem State.downE (b:State a v u e n P) (l:a+width v≤x) (h:x<2*a-7) (p:P x) :
    State a v u (e-1) n (cut a 8 P x) := by
  have lo:=b.lo;have t:=b.limits
  refine ⟨lo,b.front.cutAt (Nat.zero_le _),fun i z=>⟨b.full _ z,by unfold D;omega⟩,
    fun _ y=>b.cap _ y.1,?_,?_,?_,?_⟩
  · rw [b.veq];symm;apply Jet.digEq
    intro j z;apply and_iff_left;unfold D;omega
  · rw [b.ueq];symm;apply Jet.digEq
    intro j z;apply and_iff_left;unfold D;omega
  · have r:=popDrop (Q:=cut a 8 P x) l h p
      (by intro j t r;rw [cut];apply and_congr_right;intro _;unfold D;omega)
    rw [b.eeq,←r];omega
  rw [b.neq];symm;apply Jet.digEq
  intro j z;apply and_iff_left;unfold D;omega

theorem State.downN (b:State a v u e n P) (l:i<7) (p:P (2*a-7+i)) :
    State a v u e (n-2^i) (cut a 8 P (2*a-7+i)) := by
  have lo:=b.lo;have t:=b.limits
  refine ⟨lo,b.front.cutAt (Nat.zero_le _),fun i z=>⟨b.full _ z,by unfold D;omega⟩,
    fun _ y=>b.cap _ y.1,?_,?_,?_,?_⟩
  · rw [b.veq];symm;apply Jet.digEq
    intro j z;apply and_iff_left;unfold D;omega
  · rw [b.ueq];symm;apply Jet.digEq
    intro j z;apply and_iff_left;unfold D;omega
  · rw [b.eeq];symm;apply popEq
    intro j z d;apply and_iff_left;unfold D;omega
  rw [b.neq];symm;apply Jet.digDrop l p
  intro j z;rw [cut];apply and_congr_right;intro _;unfold D;omega

end
end Interval.Eight.Little
