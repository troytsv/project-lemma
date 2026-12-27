import TinyEightQuietSpec
import TinyEightFlash

namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 1500000
set_option maxRecDepth 120000
variable {a g j w y z d : Nat} {P : Board}

abbrev score (g j y z w:Nat) : Prop :=
  let m:=lamp j y w - 2^z
  m<2^19 ∧ (∀ i:Fin 19,m.testBit i.val ↔
    (i.val<13 ∧ i.val≠j ∧ i.val≠y ∧ i.val≠z) ∨ (13≤i.val ∧ w.testBit (i.val-13))) ∧
  wins g (parity j y z) m

abbrev pass (g j z:Nat) :=
  score g j 4 z 0 ∧ score g j 4 z 6 ∧ score g j 4 z 10 ∧
  (j=9 ∨ j=10 → score g j 4 z 12) ∧ score g j 2 z 0 ∧
  score g j 5 z 30 ∧ score g j 13 z 46

instance (g j y z w:Nat) : Decidable (score g j y z w) := by
  unfold score; dsimp only;infer_instance

instance (g j z:Nat) : Decidable (pass g j z) := by unfold pass;infer_instance

theorem lateCheck : ∀ h:Fin 2,∀ j:Fin 14,valid (3+h.val) j.val →
    ∀ z:Fin 13,8≤z.val → z.val≠j.val → pass (3+h.val) j.val z.val := by decide +kernel

theorem lateAllowed (lo:31≤a) (odd:a%2=1) (b:Calm a g j P) (r:a-5≤z) (u:z<a) (p:P z)
    (l:2≤y) (t:y≤6) (safe:j≤a-7+y)
    (data:∀ i,i<6 → ((i<y ∧ P (a+i)) ↔ w.testBit i))
    (adm:∀ k q, tag a j=k → tag a z=q → pass g k q → score g k (tag a y) q w) :
    Play a 8 (mark a g) true (cut a 8 P z) := by
  have hg:=b.mode
  have jl:=b.start
  have ju:=b.stop
  have zx:=(b.row _ u).mp p
  have sz:=bounds lo z
  have sj:=bounds lo j
  have hz : tag a z≠tag a j:=by omega
  have dc:=b.toBase.ok lo
  have k:=lateCheck ⟨g-3,by omega⟩ ⟨tag a j,by omega⟩
  simp only [show 3+(g-3)=g by omega] at k
  obtain ⟨sm,eq,ok⟩:=adm _ _ rfl rfl (k dc ⟨tag a z,by omega⟩ (by dsimp;omega) hz)
  refine .pick (x:=y) ⟨(b.row _ (by omega)).mpr (by omega),by unfold D;omega⟩ ?_
  let Q:=duo a 8 P z y
  have row:∀ x,x<a→(Q x ↔ x≠j ∧ x≠y ∧ x≠z):=by
    intro x h
    simp only [Q,duo,cut,b.row x h,D]
    omega
  have top:∀ x,a≤x→(Q x ↔ x<a+y ∧ P x):=by
    intro x h
    simp only [Q,duo,cut,D]
    refine ⟨fun ⟨⟨p,_⟩,e⟩=>⟨by have:=b.stopU _ p;omega,p⟩,?_⟩
    rintro ⟨d,f⟩
    exact ⟨⟨f,by omega⟩,by omega⟩
  have roof:Roof a Q:=by
    intro i h
    by_cases a':a≤i
    · have:=((top _ a').mp h).1;omega
    omega
  have bits:∀ i,i<19→((lamp (tag a j) (tag a y) w - 2^(tag a z)).testBit i ↔ Q (cell a i)):=by
    intro i h
    have e:=eq ⟨i,h⟩
    dsimp only at e
    rw [e]
    by_cases f:i<13
    · rw [row _ (by unfold cell;split <;> omega)]
      simp only [f,true_and,show ¬13≤i by omega,false_and,or_false,Ne,tag_slot lo _ _ f]
    rw [show cell a i=a+(i-13) by unfold cell;split <;> omega,top _ (by omega),
      ←data _ (by omega)]
    simp [f,show 13≤i by omega]
  have m:3≤pop Q 6 (a-16):=by
    have v:=popfull (P:=Q) (l:=7) (r:=10) (fun i l u=>(row i (by omega)).mpr (by omega))
    have o:=Rim.popAdd Q (show 6≤7 by decide) (show 7≤a-16 by omega)
    have q:=monoPop (l:=7) Q (show 10≤a-16 by omega)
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
  change Loss a 8 (mark a g) Q
  unfold mark;unfold wins at ok
  split
  · rw [ite_eq_left (by assumption)] at ok
    have e:=monoPop (l:=6) Q (show a-16≤a-15 by omega)
    exact Cube.Head.read (by omega) roof (by omega) d sm bits ok
  rw [ite_eq_right (by assumption)] at ok
  exact Cube.Next.read (by omega) roof m d sm bits ok

end Interval.Eight.Regular
