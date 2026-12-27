import RotorBoard
import TinyFiveScanSound
import TinyFiveJoin

namespace Interval.Rotor

variable {F : Form} {a b t : Nat} {family : Nat → Matrix}

theorem silence (ha : Fits F a) (rule : WordRule F a (predicts F family a))
    (hb : b≤F.last) (ht : t≤F.head) (delay : b=F.last → t+F.delay≤a+1)
    (test : ∀ k, 1≤k → k≤b → ∃ D, Scan.check F k b t (family k) D = true) :
    Silent a F.c (Physical.Board a F.c) (b*a+t) := by
  rintro P f x small ⟨live,loss⟩
  obtain ⟨k,i,hi,rfl⟩ := coords ha x
  have ta : t<a := by
    have := F.lower
    have := F.right
    have := ha.2.1
    omega
  have ix := (row_mono hi ta).mp small
  obtain ⟨l,hole⟩ := (square ha hi).mp (f.1 _ live)
  have early : k=b → i<t := by omega
  obtain ⟨H,ok,rep,crop⟩ := front_word ha f (by omega) l (by omega) hi
    (fun eq => by have := delay (by omega); omega) small live
  obtain ⟨D,checked⟩ := test k l (by omega)
  exact Scan.excludes ha ht hole early ok crop checked ((loss_iff ha rule ok rep).mp loss)

#print axioms silence

end Interval.Rotor
