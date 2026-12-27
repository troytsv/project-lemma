import TinyNineBoard
import TinyNineScan
import TinyNineJoin

namespace Interval.Crank
open Rotor (Form Matrix Fits row_mono)

variable {F : Form} {a b t : Nat} {family : Nat → Matrix}

theorem silence (ha : Fits F a) (hc : F.c=9)
    (rule : WordRule F a (predicts F family a))
    (hb : b≤F.last) (ht : t≤F.head) (delay : b=F.last → t+F.delay≤a+1)
    (test : ∀ k, 1≤k → k≤b → ∃ D, Scan.check F k b t (family k) D = true) :
    Silent a F.c (Physical.Board a F.c) (b*a+t-7) := by
  rintro P f x small ⟨alive,loss⟩
  obtain ⟨k,i,hi,rfl⟩ := coords ha x
  have ta : t<a := by
    have := F.lower
    have := F.right
    have := ha.2.1
    omega
  have ix : k<b ∨ k=b ∧ i<t := (row_mono hi ta).mp (by omega)
  have hole := (square_all ha hc hi).mp (f.1 _ alive)
  have l := hole.1
  have early : k=b → i<t := by omega
  obtain ⟨H,ok,rep,crop⟩ := front_word ha hc f (by omega) l (by omega) hi
    (fun eq => by have := delay (by omega); omega) small alive
  obtain ⟨D,checked⟩ := test k l (by omega)
  exact Scan.excludes ha hc ht hole early ok crop checked ((loss_iff ha hc rule ok rep).mp loss)

#print axioms silence

end Interval.Crank
