import TinyEightList

namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 120000

def light (g m:Nat) : Bool :=
  if g=3 then Cube.Head.low.testBit m else Interval.Eight.Next.lowGate.testBit m

def lamp (j y w:Nat) := (8191-remove j-remove y)+8192*w
abbrev valid (g j:Nat) := j=13 ∨ 6≤j ∧ j≤13-g
abbrev flashes (g j y:Nat) := y=0 ∨ y=1 ∨ y=3 ∨ y=5 ∨ y=11 ∨ (g=4 ∧ y=10 ∧ j≠9)

abbrev correct (g j y w : Nat) (v:Bool) :=
  let m:=lamp j y w
  m<2^19 ∧ (∀ i:Fin 19,m.testBit i.val ↔
    (i.val<13 ∧ i.val≠j ∧ i.val≠y) ∨ (13≤i.val ∧ w.testBit (i.val-13))) ∧
    light g m=v

theorem noCheck : ∀ h:Fin 2,∀ j:Fin 14,valid (3+h.val) j.val → ∀ w:Fin 64,
    (w.val=63 ∨ ¬w.val.testBit 0) → correct (3+h.val) j.val 13 w.val false := by decide +kernel

theorem fireCheck : ∀ h:Fin 2,∀ j:Fin 14,valid (3+h.val) j.val → ∀ y:Fin 12,
    flashes (3+h.val) j.val y.val →
    correct (3+h.val) j.val y.val (2^(min 6 y.val)-1) true := by decide +kernel

variable {a j y z d g w : Nat} {P : Board}

structure Base (a g j : Nat) (P:Board) : Prop where
  mode : g=3 ∨ g=4
  start : 14≤j
  stop : j≤a-g
  row : ∀ x,x<a→(P x ↔ x≠j)

theorem Base.ok (lo:31≤a) (b:Base a g j P) : valid g (tag a j) := by
  have q:=bounds lo j
  rcases b with ⟨h,l,r,_⟩
  unfold valid;omega

theorem signals {v:Bool} (lo:31≤a) (hg:g=3∨g=4) (q:correct g j y w v)
    (h:P 8) (row:∀ i,i<13→(P (cell a i) ↔ i≠j ∧ i≠y))
    (u:∀ i,i<6→(P (a+i) ↔ w.testBit i)) :
    mark a g P ↔ v := by
  obtain ⟨s,e,d⟩:=q
  have view : View a P (lamp j y w) := by
    refine ⟨s,?_⟩
    intro i g
    have eq:=e ⟨i,g⟩
    dsimp only at eq
    rw [eq]
    by_cases q:i<13
    · simp only [q,true_and,show ¬13≤i by omega,false_and,or_false,row i q]
    rw [show cell a i=a+(i-13) by unfold cell;split <;> omega,u _ (by omega)]
    simp [q,show 13≤i by omega]
  have r:0<pop P 6 (a-16) := by
    have z:=popDrop (Q:=fun x=>P x ∧ x≠8) (show 6≤8 by decide)
      (show 8<a-16 by omega) h (fun _ _ _=>Iff.rfl)
    omega
  unfold light at d
  rcases hg with rfl|rfl
  · have r':west a P≠0 := by
      unfold west;have:=monoPop (l:=6) P (show a-16≤a-15 by omega);omega
    rw [mark,ite_eq_left rfl,←Cube.Head.mark_ok (by omega) view]
    simp only [r',false_and,false_or]
    exact Bool.eq_iff_iff.mp d
  rw [mark,ite_eq_right (by decide),Interval.Eight.Next.gTrig_read view]
  simp only [Nat.ne_of_gt r,false_and,or_false]
  exact Bool.eq_iff_iff.mp d

def rich (a:Nat) (P:Board) := ∀ i,i<6→P (a+i)

theorem clear (lo:31≤a) (b:Base a g j P) (p:rich a P ∨ ¬P a) : ¬mark a g P := by
  obtain ⟨w,s,h⟩:=write a (fun i=>P (a+i)) 6
  have u:∀ i,i<6→(P (a+i) ↔ w.testBit i) := by
    intro i l;simpa only [cell,ite_eq_left l] using (h i l).symm
  have l:=b.ok lo
  have hg:=b.mode
  have d:=noCheck ⟨g-3,by omega⟩ ⟨tag a j,by unfold valid at l;omega⟩
  simp only [show 3+(g-3)=g by omega] at d
  have n:w=63 ∨ ¬w.testBit 0 := by
    rcases p with p|p
    · left
      apply Nat.eq_of_testBit_eq
      intro i
      have v:63=2^6-1:=by decide
      rw [v,Nat.testBit_two_pow_sub_one]
      by_cases z:i<6
      · simp [z,(u i z).mp (p i z)]
      have := Nat.pow_le_pow_right (by decide:0<2) (by omega:6≤i)
      simp [z,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s this)]
    exact Or.inr (fun x=>p ((u 0 (by decide)).mpr x))
  have t:=b.start
  have row:∀ i,i<13 → (P (cell a i) ↔ i≠tag a j ∧ i≠13) := by
    intro i e
    rw [b.row _ (by unfold cell;split <;> omega),and_iff_left (by omega)]
    exact not_congr (tag_slot lo _ _ e)
  exact fun x=>Bool.false_ne_true ((signals lo hg (d l ⟨w,s⟩ n)
    ((b.row _ (by omega)).mpr (by omega)) row u).mp x)

end Interval.Eight.Regular
