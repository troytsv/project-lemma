import TinyEightGate
namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 120000

def remove (t:Nat) := if t=13 then 0 else 2^t
def image (j y z d:Nat) := 2^(13+d)-1-remove j-remove y-remove z

def wins (g r m:Nat) :=
  if g=3 then Cube.Head.good r m else Cube.Next.good r m

instance (g j y z d:Nat) : Decidable (form g j y z d) := by unfold form; infer_instance
instance (g r m:Nat) : Decidable (wins g r m) := by unfold wins;split <;> infer_instance
instance (j y z d i:Nat) : Decidable (on j y z d i) := by unfold on;split <;> infer_instance

abbrev result (g j y z d : Nat) := form g j y z d →
  let m:=image j y z d
  m<2^19 ∧ (∀ i:Fin 19,m.testBit i.val ↔ on j y z d i.val) ∧
  wins g (parity j y z) m

theorem table : ∀ h:Fin 2,∀ j:Fin 14,∀ z:Fin 15,
    result (3+h.val) j.val 1 z.val 0 ∧
    result (3+h.val) j.val 2 z.val 2 ∧
    result (3+h.val) j.val 13 z.val 6 := by decide +kernel

variable {a j y z d g : Nat} {P : Board}
def mark (a g:Nat) : Mark :=
  if g=3 then Interval.Eight.Head.trigger a else Interval.Eight.Next.gTrig a

theorem finish (lo:31≤a) (o:a%2=1) (f:fit a g j y z d) (b:ends a j y z d P) :
    Loss a 8 (mark a g) P := by
  have p:=shape lo f
  have hg:g=3∨g=4:=f.1
  have t:=table ⟨g-3,by omega⟩ ⟨tag a j,by unfold form at p;omega⟩
    ⟨tag a z,by unfold form at p;omega⟩
  simp only [show 3+(g-3)=g by omega] at t
  have r : result g (tag a j) (tag a y) (tag a z) d := by
    rcases p.2.2 with ⟨q,_,_,rfl⟩|⟨q,_,rfl⟩|⟨q,_,_,_,_,rfl⟩
    · rw [q];exact t.1
    · rw [q];exact t.2.1
    · rw [q];exact t.2.2
  obtain ⟨s,u,w⟩:=r p
  have bits : ∀ i,i<19 → ((image (tag a j) (tag a y) (tag a z) d).testBit i ↔ P (cell a i)) :=
    fun i h=>(u ⟨i,h⟩).trans (word lo f b h).symm
  unfold mark
  unfold wins at w
  split
  · rw [ite_eq_left (by assumption)] at w
    have h:=many lo f b
    have v:=monoPop (l:=6) P (show a-16≤a-15 by omega)
    exact Cube.Head.read (by omega) (tr lo f b) (by omega) (mid lo o f b) s bits w
  rw [ite_eq_right (by assumption)] at w
  exact Cube.Next.read (by omega) (tr lo f b) (many lo f b) (mid lo o f b) s bits w

#print axioms finish
end Interval.Eight.Regular
