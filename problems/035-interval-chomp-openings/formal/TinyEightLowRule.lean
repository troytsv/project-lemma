import TinyEightLowMasks
namespace Interval.Eight.Rock
open Cube
noncomputable section
variable {a g i j k l m n r x y z b d : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

def wipe (p b:Nat) : Nat → Nat
  | 0 => p
  | k+1 => duplicate 13 (b+k) (wipe p b k)

def drop (z b:Nat) : Nat → Nat
  | 0 => z
  | k+1 => drop (if z.testBit (b+k) then z-2^(b+k) else z) b k

def fromBit (i j:Nat) := if j<i then 6+j else 7+j
def lenBit (i j:Nat) := if j<i then i-j else 6-j
def child (i z j:Nat) := drop (z-2^j) (fromBit i j) (lenBit i j)

def attacks (p i:Nat) :=
  either (fun j => lift 13 j (wipe p (fromBit i j) (lenBit i j))) 13


def plug (p i:Nat) := jam 13 (word p i) (7-i)
def lock (g i:Nat) :=
  early g ||| endMask g (1-d0 i) |||
  either (fun j=>lift 19 (6+j) (endMask g (d0 i))) (i+1)
def jump (g i j : Nat) :=
  (sky (6+j) &&& plug (if j=6 then endMask g 1 else lift 19 j (endMask g 0)) i) |||
  ((sky 13 ^^^ sky (6+j)) &&& wipe (wipe (answer g j) (6+i) (j-i)) i 1)
def skips (g i : Nat) :=
  either (fun j=> if i<j then jump g i j else 0) 7
def bad (i:Nat) :=
  either (fun j=> if i<j then (sky 13 ^^^ sky (6+j)) &&& (sky 13 ^^^ plane (j-1) 13) else 0) 7
def formula (g i:Nat) :=
  base g i ||| ((sky 13 ^^^ sky (i+6)) &&& (sky 13 ^^^
    (plug (lock g i) i ||| skips g i ||| attacks (answer g i) i)))

def verdict (g i:Nat) :=
  ((answer g i ||| bad i) == (formula g i ||| bad i)) && decide (base g i < 1 <<< 2^(i+6))

theorem audit : ∀ g:Fin 2, ∀ i:Fin 7, verdict (3+g.val) i.val = true := by decide +kernel

theorem wipes (p : Nat) (s:z<2^13) (d:b+k≤13 ∨ k=0) :
    (wipe p b k).testBit z=p.testBit (drop z b k) ∧ drop z b k < 2^13 ∧
    ∀ j, ((drop z b k).testBit j ↔ z.testBit j ∧ (j<b ∨ b+k≤j)) := by
  induction k generalizing z with
  | zero => exact ⟨rfl,s,fun _=> (and_iff_left (by omega)).symm⟩
  | succ k ih =>
    let v:=if z.testBit (b+k) then z-2^(b+k) else z
    have t:=ih (z:=v) (by unfold v;split;exact Nat.lt_of_le_of_lt (Nat.sub_le ..) s;exact s) (by omega)
    rw [wipe,dup_ok (by omega) s,drop]
    refine ⟨t.1,t.2.1,?_⟩
    intro j
    rw [t.2.2 j,show v.testBit j ↔ z.testBit j ∧ j≠b+k from swap z _ j]
    by_cases e:z.testBit j=true <;> simp [e] <;> omega

theorem exit (h:i≤6) (s:z<2^13) (_r:j<13) (q:z.testBit j) :
    child i z j<2^13 ∧ ∀ k, ((child i z j).testBit k ↔ z.testBit k ∧ k≠j ∧
      (k<fromBit i j ∨ fromBit i j + lenBit i j≤k)) := by
  have t:=wipes 0 (show z-2^j<2^13 from Nat.lt_of_le_of_lt (Nat.sub_le ..) s) (b:=fromBit i j) (k:=lenBit i j)
    (by unfold fromBit lenBit;split <;> omega)
  refine ⟨t.2.1,?_⟩
  intro k
  rw [child,t.2.2 k,erase q,and_assoc]

theorem attack (h:i≤6) (s:z<2^13) (p:Nat) :
    (attacks p i).testBit z ↔ ∃ j,j<13 ∧ z.testBit j ∧ p.testBit (child i z j) := by
  rw [attacks,some_eq]
  apply exists_congr
  intro j
  apply and_congr_right
  intro r
  rw [lift_ok r s,(wipes p (show z-2^j<2^13 from Nat.lt_of_le_of_lt (Nat.sub_le ..) s) (b:=fromBit i j) (k:=lenBit i j)
    (by unfold fromBit lenBit;split <;> omega)).1,Bool.and_eq_true]
  exact Iff.rfl


theorem sky_at (n m:Nat) : (sky n).testBit m=decide (m<2^n) := by simp [sky,Nat.shiftLeft_eq]
theorem plug_at (h:i≤6) (s:z<2^13) (p:Nat) :
    (plug p i).testBit z=p.testBit (pos i (z%2^(i+6))) := by
  rw [plug,jam_ok (by omega) s,show 13-(7-i)=i+6 by omega,word_ok _ h (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem bad_at (s:z<2^13) :
    (bad i).testBit z ↔ ∃ j,i<j ∧ j≤6 ∧ 2^(6+j)≤z ∧ ¬z.testBit (j-1) := by
  rw [bad,some_eq]
  apply exists_congr
  intro j
  by_cases l:i<j
  · by_cases u:j<7
    · rw [ite_eq_left l,Nat.testBit_and,Nat.testBit_xor,sky_ok s,sky_at,
        Nat.testBit_xor,sky_ok s,plane_ok _ _ _ (by omega)]
      simp [s,l,u,show j≤6 by omega]
    simp [u,show ¬j≤6 by omega]
  simp [l]

theorem rule (g0:g=3 ∨ g=4) (h:i≤6) (s:z<2^13) (b:¬(bad i).testBit z) :
    (answer g i).testBit z ↔
    if z<2^(i+6) then (base g i).testBit z=true else
      ¬ (lock g i).testBit (pos i (z%2^(i+6))) ∧
      ¬ (∃ j,i<j ∧ j≤6 ∧ (jump g i j).testBit z) ∧
      ¬ ∃ j,j<13 ∧ z.testBit j ∧ (answer g i).testBit (child i z j) := by
  have t:=audit ⟨g-3,by omega⟩ ⟨i,by omega⟩
  simp only [verdict,show 3+(g-3)=g by omega,Bool.and_eq_true,beq_iff_eq] at t
  have a:=congrArg (fun q:Nat=>q.testBit z) t.1
  simp only [Nat.testBit_or,Bool.eq_false_iff.mpr b,Bool.or_false] at a
  conv=>lhs;rw [a,formula,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,sky_ok s]
  split
  · rename_i l
    simp [sky_ok l]
  rename_i l
  have b0 : base g i<2^(2^(i+6)):=by simpa [Nat.shiftLeft_eq] using t.2
  have b1 :=Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0 (Nat.pow_le_pow_right (by decide:0<2) (Nat.le_of_not_gt l)))
  have e : (skips g i).testBit z ↔ ∃ j,i<j ∧ j≤6 ∧ (jump g i j).testBit z := by
    rw [skips,some_eq];apply exists_congr;intro j
    by_cases f:i<j
    · simp [f,show j<7 ↔ j≤6 by omega]
    simp [f]
  rw [b1,show (sky (i+6)).testBit z=false by simp [sky_at,l],
    Nat.testBit_xor,sky_ok s,Nat.testBit_or,Nat.testBit_or,plug_at h s]
  simp only [Bool.false_or,Bool.true_xor,Bool.not_false,Bool.true_and,Bool.not_eq_true',
    ←Bool.not_eq_true,Bool.or_eq_true,attack h s,e,not_or,and_assoc]
#print axioms rule

end
end Interval.Eight.Rock
