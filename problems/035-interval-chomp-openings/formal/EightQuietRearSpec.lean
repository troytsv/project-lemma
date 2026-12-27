import EightJetDigits
namespace Interval.Eight
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {a m i n j x : Nat} {P:Board}

def rearMask : Nat → Nat
  | 6 => 0x4114144114414114144141144114144141141441144141141441411441141441
  | 8 => 0xff0f00ff00f0ff0f00f0ff00ff0f00f00000ff0000000000000000000000ff0
  | 10 => 0xffffffff0000ffff00000000ffff00000000000000000000000000000000
  | 12 => 0xffffffffffffffff00000000000000000000000000000000
  | _ => 0

def rear (a:Nat) (P:Board) (y:Nat) := (rearMask y).testBit (Jet.digits P (2*a-1) 8) = true

namespace Rear

def tally (m i:Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally m i n + (if m.testBit (i+n) then 1 else 0)

theorem tracks (h:∀ j,j<n→(m.testBit (i+j) ↔ P (x+j))) :
    tally m i n = pop P x (x+n) := by
  induction n with
  | zero => exact (pop0 (by intros;omega)).symm
  | succ n ih =>
    rw [tally,Nat.add_succ,pop,ite_eq_left (show x≤x+n by omega),ih (fun j l=>h j (by omega))]
    congr 1
    rcases digit P (x+n) with ⟨e,p⟩|⟨e,p⟩
    · rw [e,ite_eq_left ((h _ (by omega)).mpr p)]
    rw [e,ite_eq_right (mt (h _ (by omega)).mp p)]

theorem six : ∀ m : Fin 256, (rearMask 6).testBit m.val ↔
    ¬m.val.testBit 0 ∧ tally m.val 1 6%2=0 := by decide +kernel

end Rear

theorem rearSix (lo:31≤a) : rear a P 6 ↔ ¬P (2*a-1) ∧ pop P (2*a) (2*a+6)%2=0 := by
  let m:=Jet.digits P (2*a-1) 8
  have q : m<256:=Jet.width _ _ _
  have h : ∀ j,j<8 → (m.testBit j ↔ P (2*a-1+j)) := fun _ r=>Jet.digBit _ _ r
  have t : Rear.tally m 1 6=pop P (2*a) (2*a+6):=by
    apply Rear.tracks
    intro j r;rw [h _ (by omega),show 2*a-1+(1+j)=2*a+j by omega]
  exact (Rear.six ⟨m,q⟩).trans (by dsimp only;rw [t,h _ (by decide),Nat.add_zero])
#print axioms rearSix
end
end Interval.Eight
