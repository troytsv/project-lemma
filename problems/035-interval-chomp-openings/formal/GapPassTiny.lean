import GapPassTinyWide
import ZeroPassHTip
import CrestPassDawnLane
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.Film
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem tinyFour (s : Bounds a c k m) (f:Room a c (3*a) P) (q:∀ t,t<a → (P (3*a+t) ↔ t≠5 ∧ t≠k+4))
    (cap:∀ z,4*a≤z → (P z ↔ z=4*a+1)) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have high (z) (p:P z) (l:4*a≤z):z=4*a+1:=(cap z l).mp p
  have e:hs a P%2=1:=by
    unfold hs
    rw [grow _ (by omega),bit1 (show hole a P a by intro p;have :=high _ p (by omega);omega),
      Incline.double (i:=5) (x:=k+4) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro t l u;rw [CrestPass.hole,q _ u];omega)]
  have zero: P (3*a):=(q 0 (by omega)).mpr (by omega)
  have one: P (3*a+1):=(q 1 (by omega)).mpr (by omega)
  refine ZeroRead.Spur.tipOnly (i:=0) s f zero one ((cap _ (by omega)).mpr rfl)
    (fun t l u _=>(q _ (by omega)).mpr (by omega)) e high ?_
  let R:=cut a c P (3*a+1)
  have b (t) (l:t<a): R (3*a+t) ↔ t≠1 ∧ t≠5 ∧ t≠k+4:=by
    unfold R cut D;rw [q _ l];omega
  have l:Room a c (3*a) R:=⟨f.toReady.keep s.toSize (by omega),fun z l r=>⟨f.haveAt _ l r,by unfold D;omega⟩⟩
  refine Shade.darkWide (P:=R) (i:=4) (r:=4) s l ⟨zero,by unfold D;omega⟩ ?_ ?_ ?_
    ⟨by omega,by omega,(b _ (by omega)).mpr (by omega),?_⟩ (fun h=>h.2 (.inl rfl))
    (by omega) ?_ (.inr (by omega)) (by omega) (fun t=>((b _ (by omega)).mp t).2.2 rfl) ?_
  · intro z p;apply Nat.lt_of_not_ge;intro g;exact p.2 (.inr (.inl (by have :=high z p.1 g;omega)))
  · unfold R hs;unfold hs at e;rw [←toggle (by omega) (by omega) one c];omega
  · rw [pop0 (by intro j a u p;exact p ((b _ (by omega)).mpr (by omega)))];omega
  · intro t l u o;rw [b _ (by omega),b _ (by omega)];omega
  · intro t l u;rw [b _ (by omega)];omega
  intro t l u;exact (b _ (by omega)).mpr (by omega)

#print axioms tinyFour
end
end Screen.DuoPass.FifthHigh
