import FanFifthBCut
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
theorem Jet.corner (s : Bounds a c k m) (b : Jet a c k m 0 g P)
    (v:k+4<t) (u:t≤k+m-1) :
    Answer a c P (3*a+t) (3*a+(2*a-1-g)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=b.e
  have p:= (b.q t (by omega)).mpr (by unfold face;omega)
  have q:= (b.q (2*a-1-g) (by omega)).mpr (by unfold face;omega)
  let R:=duo a c P (3*a+t) (3*a+(2*a-1-g))
  have qr (i) (v:i≤a) : R (3*a+i) ↔ i≠k+4 ∧ i≠t ∧ i<a-1 := by
    unfold R;rw [duo_eq,b.q i v];unfold face Gone D;omega
  refine ⟨p,⟨q,by unfold D;omega⟩,matched (P:=R) s
    ⟨b.toBand.take s (by omega) (by omega) (j:=k+3) (by unfold stop;omega)
       (by intro z h l;have :=b.top _ h;unfold Gone D;omega),
      (qr 0 (by omega)).mpr (by omega),(qr 1 (by omega)).mpr (by omega),
      (qr 5 (by omega)).mpr (by omega),
      Narrow.two (by omega) (by omega) (by omega) (by omega) p q (by omega) b.even c,
      fun i l u _=>(qr i (by omega)).mpr (by omega)⟩
    ((qr 2 (by omega)).mpr (by omega)) ?_ ?_⟩
  · rw [show 4*a=3*a+a by omega,qr _ (by omega)];omega
  rw [Nat.add_assoc (3*a) k,qr _ (by omega)];omega

theorem Jet.tall (s : Bounds a c k m) (b : Jet a c k m 0 g P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply b.toDock.play s
  intro Q h _ eq x u
  have J : Jet a c k m 0 g Q := ⟨h,b.ok,b.e,fun i q=>(eq _ (by omega)).trans (b.q _ q),
    fun l=>False.elim (l rfl)⟩
  by_cases l:x≤3*a
  · exact J.low s _ l
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  rintro ⟨p,r⟩
  by_cases d:i<m-1 ∨ i=a ∨ i=a-1
  · exact J.base s p (by omega) (by omega) ⟨p,r⟩
  by_cases v:i=m
  · subst i;exact ((J.trim s (t:=m-1) (by unfold okay;omega) (by omega)).flip
      (by unfold D;omega)).reject ⟨p,r⟩
  by_cases high : k+4<i
  · exact (J.corner s high (by omega)).reject ⟨p,r⟩
  have :=(J.q i (by omega)).mp p;unfold face at this
  exact (J.trim s (t:=i) (by unfold okay;omega) (by omega)).reject ⟨p,r⟩
#print axioms Jet.tall
end Ends
end
end Screen.DuoPass.FanFifth
