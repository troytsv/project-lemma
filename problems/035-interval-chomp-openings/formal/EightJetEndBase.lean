import EightJetEndStep
import EightJetEndRegistry
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

def origin (f:Bool) := if f then 2^41-1-2^31-2^39 else 2^41-1
structure Base (a:Nat) (P:Board) (f:Bool) : Prop where
  lo:31≤a
  odd:a%2=1
  front:Front a 8 (initial a) 0 P
  body:∀ z,z<3*a-14→(P z ↔ initial a z ∧
      (f=false ∨ (z≠2*a-3 ∧ z≠2*a-15 ∧ z<3*a-15)))
  roof:f=true → ∀ z,P z→z<3*a-15
variable {f:Bool}

theorem originBits : ∀ f:Bool,∀ i:Fin 41, (origin f).testBit i.val ↔
    f=false ∨ (i.val≠31 ∧ i.val≠39) := by decide +kernel

theorem Base.row (b:Base a P f) : BoardRead a P (origin f) := by
  have lo:=b.lo
  intro i h r
  have z:=originBits f ⟨i,by omega⟩;dsimp only at z
  rw [z,b.body _ (by unfold pos;repeat' first|omega|split)]
  unfold initial hole pos;cases f <;>simp <;>repeat' first|omega|split

theorem Base.center (b:Base a P f) : band a P%2=1 := by
  have lo:=b.lo;have o:=b.odd
  rw [band,popfull (by intro i l h;rw [b.body _ (by omega)];unfold initial hole;omega)]
  omega

theorem Base.stock (b:Base a P f) : ((origin f).testBit 39 ↔ mass a P%2=1) := by
  have lo:=b.lo;have o:=b.odd
  unfold mass
  cases f
  · rw [popfull (by intro i l h;rw [b.body _ (by omega)];unfold initial hole;simp;omega)]
    exact iff_of_true (by decide) (by omega)
  have q:=popDrop (P:=fun _=>True) (Q:=P) (show a+11≤2*a-15 by omega) (show 2*a-15<2*a-7 by omega)
      (show (fun _ : Nat=>True) (2*a-15) from trivial)
      (by
        intro i l h
        have w:initial a i:=by unfold initial hole;omega
        rw [b.body _ (by omega),and_iff_right w,or_iff_right (by decide),
          and_iff_right (show i≠2*a-3 by omega),and_iff_left (show i<3*a-15 by omega),and_iff_right trivial])
  rw [popfull (fun _ _ _=>trivial)] at q
  exact iff_of_false (by decide) (by omega)

theorem Base.dark (b:Base a P f) : ¬trigger a P := by
  rw [b.row.signal b.lo];cases f <;>decide +kernel

theorem Base.active (b:Base a P f) (l:x<a-12 ∨ a-3≤x) (h:x<2*a-15) : P x := by
  have lo:=b.lo;rw [b.body _ (by omega)];unfold initial hole;omega

theorem Base.warm (b:Base a P f) (h:i<5 ∨ i=11 ∨ i=12 ∨ i=13) :
    trigger a (cut a 8 P (pos a i)) := by
  have test:∀ f:Bool,∀ i:Fin 14, (i.val<5 ∨ 11≤i.val)→alarm (move (origin f) i.val)=true:=by decide +kernel
  have d:Pick a i (pos a i):=by unfold Pick;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [(b.row.after b.lo (by omega) d).signal b.lo]
  exact test f ⟨i,by omega⟩ (by simp;omega)

end
end Interval.Eight.Jet.End
