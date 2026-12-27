import TinyEightCalm
namespace Interval.Eight.Regular
open Cube
variable {a g j y z w : Nat} {P Q : Board}

def spot (g j y z w:Nat) : Prop :=
  let m:=lamp j y w - (if z<13 then 2^z else 0)
  m<2^19 ∧ (∀ i:Fin 19,m.testBit i.val ↔
    (i.val<13 ∧ i.val≠j ∧ i.val≠y ∧ i.val≠z) ∨ (13≤i.val ∧ w.testBit (i.val-13))) ∧
  wins g (parity j y z) m

instance (g j y z w:Nat) : Decidable (spot g j y z w) := by
  unfold spot;dsimp only;infer_instance

theorem wall (lo:31≤a) (odd:a%2=1) (b:Base a g j P)
    (t:y≤6) (l:y<z) (zx:z≠j)
    (row:∀ x,x<a→(Q x↔x≠j ∧ x≠y ∧ x≠z)) (roof:Roof a Q)
    (data:∀ i,i<6→(Q (a+i) ↔ w.testBit i))
    (s:spot g (tag a j) (tag a y) (tag a z) w) :
    Loss a 8 (mark a g) Q := by
  obtain ⟨sm,eq,ok⟩:=s
  have jl:=b.start
  have bits:∀ i,i<19→((lamp (tag a j) (tag a y) w - (if tag a z<13 then 2^(tag a z) else 0)).testBit i ↔ Q (cell a i)):=by
    intro i h
    have e:=eq ⟨i,h⟩
    dsimp only at e
    rw [e]
    by_cases f:i<13
    · rw [row _ (by unfold cell;split <;> omega)]
      simp only [f,true_and,show ¬13≤i by omega,false_and,or_false,Ne,tag_slot lo _ _ f]
    rw [show cell a i=a+(i-13) by unfold cell;split <;> omega,data _ (by omega)]
    simp [f,show 13≤i by omega]
  have m:3≤pop Q 6 (a-16):=by
    have r1: 3≤pop Q 7 13 := by
      have u: z<10 ∨ 10≤z:=by omega
      rcases u with h|h
      · have v:=popfull (P:=Q) (l:=10) (r:=13) (fun i l u=>(row i (by omega)).mpr (by omega))
        have o:=Rim.popAdd Q (show 7≤10 by decide) (show 10≤13 by decide)
        omega
      have v:=popfull (P:=Q) (l:=7) (r:=10) (fun i l u=>(row i (by omega)).mpr (by omega))
      have e:=monoPop (l:=7) Q (show 10≤13 by decide);omega
    have o:=Rim.popAdd Q (show 6≤7 by decide) (show 7≤a-16 by omega)
    have q:=monoPop (l:=7) Q (show 13≤a-16 by omega)
    omega
  have d : pop Q 6 (a-7)%2=parity (tag a j) (tag a y) (tag a z):=by
    have x:=drop (P:=fun _=>True) a j lo (by simp)
    have v:=drop (P:=fun t=>True ∧ t≠j) a y lo (by intro _ _;exact ⟨trivial,by omega⟩)
    have k:=drop (P:=fun t=>(True ∧ t≠j) ∧ t≠y) a z lo (by intro _ _;exact ⟨⟨trivial,by omega⟩,by omega⟩)
    have a0:=popfull (P:=fun _=>True) (l:=6) (r:=a-7) (by simp)
    have d : pop Q 6 (a-7)=pop (fun t=>((True ∧ t≠j) ∧ t≠y) ∧ t≠z) 6 (a-7) := by
      apply popEq;intro i h u;rw [row _ (by omega)]
      simp [and_assoc]
    unfold parity
    omega
  unfold mark;unfold wins at ok
  split
  · rw [ite_eq_left (by assumption)] at ok
    have e:=monoPop (l:=6) Q (show a-16≤a-15 by omega)
    exact Cube.Head.read (by omega) roof (by omega) d sm bits ok
  rw [ite_eq_right (by assumption)] at ok
  exact Cube.Next.read (by omega) roof m d sm bits ok

end Interval.Eight.Regular
