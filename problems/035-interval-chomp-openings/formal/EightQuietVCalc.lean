import EightQuietVState
import EightQuietVBook
import EightQuietVBits
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem State.checked (b:State a v u e n P) (hg:g=3∨g=4) (p:0<v) : check g v u := by
  have h:u/2^(run v)<128:=by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm,show 128=2^7 by decide,←Nat.pow_add]
    exact b.usize
  have k:=Jet.get (p:=fun x=>check g v (usual v x)) (Little.checked hg p b.vsize) h
  rw [usual,Nat.mul_add,Nat.mul_one] at k
  have d:=Nat.mod_add_div u (2^run v)
  rw [b.low] at d
  rwa [show 2^run v*(u/2^run v)+2^run v-1=u by have:=Nat.two_pow_pos (run v);omega] at k

def near (g v u n:Nat) :=
  (∃ y,y<7 ∧ first g y v u n) ∨ ∃ i,i<run v ∧ second g (i+7) v u

def soft (g v u e n:Nat) :=
    (∃ j,j<5 ∧ v.testBit j ∧ (trim g v u e (v-2^j)).testBit n) ∨
    (∃ i,i<width v ∧ u.testBit i ∧ (trim g v (u-2^i) e (v%2^i)).testBit n)

def hard (g v u e n:Nat) :=
    (0<e ∧ read g v u (e-1) n) ∨ (∃ i,i<7 ∧ n.testBit i ∧ read g v u e (n-2^i))

def mid (g v u e:Nat) := center g u (span u v) ∨ (0<e ∧ center g u (span u v+1))
def farHit (g v u e n:Nat) := (tail g u (label u (span u v+e))).testBit n = true

theorem fix_at (h:n<128) (g v u:Nat) : (fixed g v u).testBit n ↔
    center g u (span u v) ∨ near g v u n := by
  have r:(firsts g v u).testBit n ↔ ∃ y,y<7 ∧ first g y v u n:= by
    rw [firsts,some_eq]
    exact exists_congr (fun _=>and_congr_right fun l=>by rw [lineAt h l])
  have y:∀ j, Jet.every (fun i=> !second g (i+7) v u) j ↔ ¬∃i,i<j ∧ second g (i+7) v u:=by
    intro j;induction j with
    | zero=>simp [Jet.every]
    | succ j ih=>
      rw [Jet.every,Bool.and_eq_true,Bool.not_eq_true',ih]
      constructor
      · rintro ⟨d,q⟩ ⟨i,l,k⟩
        by_cases b:i=j
        · subst i;rw [d] at k;contradiction
        exact q ⟨_,by omega,k⟩
      intro e
      exact ⟨Bool.eq_false_iff.mpr fun w=>e ⟨_,by omega,w⟩,fun ⟨_,l,k⟩=>e ⟨_,by omega,k⟩⟩
  unfold fixed near
  simp only [y]
  split
  · exact iff_of_true (sky_ok (n:=7) h) (Or.inl ‹_›)
  rename_i c
  rw [or_iff_right c]
  split
  · rename_i z;rw [r,or_iff_left z]
  rename_i z;exact iff_of_true (sky_ok (n:=7) h) (Or.inr (Classical.not_not.mp z))

theorem less_at (g v u e n:Nat) : (less g v u e).testBit n ↔ soft g v u e n := by
  rw [less,Nat.testBit_or,Bool.or_eq_true,some_eq,some_eq,soft]
  apply or_congr <;>apply exists_congr <;>intro i <;>apply and_congr_right <;>intro _ <;>
    split <;>simp [*]

theorem State.arithmetic (b:State a v u e n P) (hg:g=3∨g=4) (p:0<v) :
    read g v u e n ↔ ¬(near g v u n ∨ mid g v u e ∨ farHit g v u e n ∨
       soft g v u e n ∨ hard g v u e n) := by
  have d:(either (fun i=>lift 7 i (code g v u e)) 7).testBit n ↔
      ∃ i,i<7 ∧ n.testBit i ∧ read g v u e (n-2^i) := by
    rw [some_eq]
    exact exists_congr (fun _=>and_congr_right fun l=>by rw [lift_ok l b.nsize,Bool.and_eq_true];rfl)
  have r: (if e>0 then code g v u (e-1) else 0).testBit n ↔ (0<e ∧ read g v u (e-1) n) := by
    split <;>simp [read, *]
  rw [formula (b.checked hg p) b.nsize,acts]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h;exact iff_of_false (fun f=>f (sky_ok (n:=7) b.nsize))
      (fun f=>f (.inr (.inl (.inr h))))
  simp only [Nat.testBit_or,Bool.or_eq_true,fix_at b.nsize,less_at,d,r,hard,mid,farHit]
  grind only

end
end Interval.Eight.Little
