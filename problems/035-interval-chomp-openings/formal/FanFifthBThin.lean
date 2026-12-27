import FanFifthBJet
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
theorem Jet.five (s : Bounds a c k m) (b : Jet a c k m t g P) :
    Answer a c P (3*a+5) (3*a+(2*a-1-g)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=b.e
  exact b.pin s (by omega) (by omega) b.q5 (by omega) (j:=5) (by unfold stop;omega)
    (by omega) (by intro z p l;have :=b.top _ p;unfold D;omega)

theorem Jet.base (s : Bounds a c k m) (b : Jet a c k m t g P)
    (p : P (3*a+z)) (u : z≤a)
    (high : z<m-1 ∨ t≠0 ∨ z=a ∨ z=a-1) : ¬goodAt a c off P (3*a+z) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have e:=b.e
  have q:=(b.q z u).mp p
  unfold face at q
  by_cases d : z=2*a-1-g
  · subst z;exact ((b.five s).flip (by unfold D;omega)).reject
  by_cases l:z=0
  · exact b.low s _ (by omega)
  by_cases one:z=1
  · subst z;exact ((b.short s (z:=2) (by omega) (by omega) (by omega)).flip (by unfold D;omega)).reject
  by_cases j:z<m-1
  · by_cases r:z=3 ∨ z%2=0
    · exact (b.short s (by omega) (by omega) r).reject
    exact (b.pin s (by omega) (by omega) p (by omega) (j:=z)
      (by unfold stop;omega) (by omega) (by intro z p l;have :=b.top _ p;unfold D;omega)).reject
  have v : t≠0 := by omega
  by_cases k':z=m-1
  · exact (b.pin s (by omega) (by omega) p (by omega) (j:=m-1)
      (by have :=s.e;unfold stop;omega) (by omega)
      (by intro z p l;have :=b.slim v _ p;unfold D;omega)).reject
  exact (b.pin s (by omega) (by omega) p (by omega) (j:=m)
    (by unfold stop;omega) (by omega) (by intro z p l;have :=b.slim v _ p;unfold D;omega)).reject

theorem Jet.thin (s : Bounds a c k m) (b : Jet a c k m t g P)
    (v:t≠0) : Loss a c off P := by
  apply b.toDock.play s
  intro Q h sub eq x u
  have g : Jet a c k m t g Q := ⟨h,b.ok,b.e,fun i q=>(eq _ (by omega)).trans (b.q _ q),
    fun l z p=>b.slim l _ (sub z p)⟩
  by_cases l:x≤3*a
  · exact g.low s _ l
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  exact fun p=>g.base s p.1 (by omega) (by omega) p
#print axioms Jet.thin
end Ends
end
end Screen.DuoPass.FanFifth
