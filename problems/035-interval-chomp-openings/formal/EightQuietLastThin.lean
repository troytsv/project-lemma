import EightQuietLastFirst
import EightQuietLastLater
import TinyEightLowSpec
import TinyEightList
import EightQuietLastShape
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

def RockPass (a g:Nat) := ∀ {P:Board} {i m n:Nat},
    Front a 8 allPts 0 P → (∀ z,P z → z<a+6 ∨ 2*a-7≤z ∧ z<2*a) →
    i≤6 → ¬P i → (∀j,i<j→j≤6→P j) → View a P m → n=Jet.digits P (2*a-7) 7 →
    0<n → (Loss a 8 (Regular.mark a g) P ↔ Rock.accepted g i m n)

def bind (B:Data) (g W:Nat) := ∀ (i:Fin 6) (z:Fin 64),
    let t:=z.val
    let y:=i.val
    (if spare y t=0 then won B 0 (paint y t)=true
     else Rock.accepted g y (paint y t) (spare y t)) ↔
    W.testBit (64*y+t)

theorem firstOK : bind head 3 First.lookup := by
  unfold bind Rock.accepted;decide +kernel
theorem laterOK : bind nextData 4 Later.lookup := by
  unfold bind Rock.accepted;decide +kernel

theorem nextCell : ∀ (i:Fin 6) (z:Fin 64) (j:Fin 6), i.val<j.val →
    (paint i.val z.val).testBit j.val = true := by decide +kernel

theorem bridge (lo:31≤a) (o:a%2=1) (hm : g=3 ∧ B=head ∨ g=4 ∧ B=nextData)
    (pass:RockPass a g) (good:bind B g W) : Thin a (Regular.mark a g) W := by
  intro P y t l b f cap miss view eq live
  have ok:=good ⟨y,l⟩ ⟨t,b⟩
  dsimp only at ok
  refine Iff.trans ?_ ok
  split
  · next z=>
      have roof : Roof a P:=by
        intro i p
        rcases cap _ p with h|⟨h,r⟩
        · exact h
        have j: i-(2*a-7)<7:=by omega
        have e:=Jet.digBit P (2*a-7) j
        rw [show 2*a-7+(i-(2*a-7))=i by omega,eq,z] at e
        have :=e.mpr p;simp at this
      have m : 3≤pop P 6 (a-16) := by
        rw [popfull (by intro z h r;exact live z h (by omega))];omega
      have q : pop P 6 (a-7)%2=0 := by rw [popfull live];omega
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have m':3≤pop P 6 (a-15):=Nat.le_trans m (monoPop P (by omega))
        rw [Regular.mark,ite_eq_left rfl,Cube.Head.terminal lo roof view]
        rw [Rim.popAdd P (show 6≤a-15 by omega) (show a-15≤a-7 by omega)] at q
        unfold Cube.Head.accepts Cube.Head.ledger west east
        rw [ite_eq_right (by omega),ite_eq_right (by omega),q];rfl
      rw [Regular.mark,ite_eq_right (by decide),Cube.Next.terminal lo roof view]
      rw [Rim.popAdd P (show 6≤a-16 by omega) (show a-16≤a-7 by omega)] at q
      unfold Cube.Next.accepts Cube.Next.ledger
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),q];rfl
  next z=>
    exact pass f cap (by omega) miss (by
      intro j u r
      by_cases k:j<6
      · have h : (paint y t).testBit j:=nextCell ⟨y,l⟩ ⟨t,b⟩ ⟨j,k⟩ u
        exact (view.sees (i:=j) (by omega) (by unfold cell;rw [ite_eq_left k])).mp h
      exact live _ (by omega) (by omega)) view eq.symm (by omega)
#print axioms bridge
end
end Interval.Eight.Last

