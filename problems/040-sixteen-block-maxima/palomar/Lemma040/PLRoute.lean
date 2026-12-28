module

public import Lemma040.PLCarry

@[expose] public section

namespace Prefix16
open Heavy16 Finset Cov Cov.PreJoin Road
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Universal over the physical masks and their given weights. No new
    selection, tie convention, or prescribed order of the masks. -/
def Carries (n : Nat) (t : Tree) : Prop :=
  ∀ (F : Family) (v : Weight), Stage F v → F.card = n →
    ∃ A ∈ t.rows, Rows A ∧ ∃ e : Equiv.Perm Nat, fixes e ∧ send e F = fam A

theorem start {t : Tree} (empty : [] ∈ t.rows) : Carries 0 t := by
  intro F _ _ len
  have eq : F = ∅ := card_eq_zero.mp len
  exact ⟨[],empty,⟨List.nodup_nil,by simp⟩,Equiv.refl Nat,
    fun _ _ => rfl,by simp [eq,send,fam]⟩

/-- Only the new targets need a validity check. Renaming by itself
    could have duplicated entries or introduced nonzero high bits. -/
theorem Carries.step {n : Nat} {s t : Tree} (old : Carries n s)
    (layer : Layer s t) (valid : ∀ A ∈ t.rows, Rows A) : Carries (n+1) t := by
  intro F v h size
  have ne : F.Nonempty := card_pos.mp (by omega)
  obtain ⟨S,hs,least⟩ := exists_min_image F v ne
  have smaller : (F.erase S).card = n := by rw [card_erase_of_mem hs,size]; omega
  obtain ⟨A,ha,ok,e,fix,eq⟩ := old (F.erase S) v (h.erase hs least) smaller
  obtain ⟨_,paid⟩ := layer A ha
  obtain ⟨B,hb,perm⟩ := advance h hs least fix eq ok paid
  exact ⟨B,hb,valid B hb,perm⟩

theorem Carries.next {n : Nat} {s t : Tree} (old : Carries n s)
    (layer : Layer s t) (valid : t.ready (n+1)) : Carries (n+1) t :=
  old.step layer (fun A ha => (valid A ha).1.1)

/-- Any chain of the common 10,1560 layers. Stage only occurs up to size 10. -/
theorem chain (t : Nat → Tree) (n : Nat) (empty : [] ∈ (t 0).rows)
    (layers : ∀ i < n, Layer (t i) (t (i+1)))
    (valid : ∀ i < n, ∀ A ∈ (t (i+1)).rows, Rows A) : Carries n (t n) := by
  induction n with
  | zero => exact start empty
  | succ n ih =>
    have earlier := ih (fun i hi => layers i (Nat.lt_succ_of_lt hi))
      (fun i hi => valid i (Nat.lt_succ_of_lt hi))
    exact earlier.step (layers n (by omega)) (valid n (by omega))

theorem six_layers {t0 t1 t2 t3 t4 t5 t6 : Tree} (empty : [] ∈ t0.rows)
    (p1 : Layer t0 t1) (r1 : t1.ready 1) (p2 : Layer t1 t2) (r2 : t2.ready 2)
    (p3 : Layer t2 t3) (r3 : t3.ready 3) (p4 : Layer t3 t4) (r4 : t4.ready 4)
    (p5 : Layer t4 t5) (r5 : t5.ready 5) (p6 : Layer t5 t6) (r6 : t6.ready 6) :
    Carries 6 t6 :=
  ((((((start empty).next p1 r1).next p2 r2).next p3 r3).next p4 r4).next p5 r5).next p6 r6

/-- The same chosen six and weights occupy a literal legal length-six row. -/
theorem representative {F : Family} {v : Weight} {x : ℝ} {n : Nat} (h : Six F v x n)
    {t : Tree} (rep : Carries 6 t) (valid : t.ready 6) :
    ∃ A ∈ t.rows, Question.legal A ∧ A.length = 6 ∧
      ∃ e : Equiv.Perm Nat, fixes e ∧ send e F = fam A ∧
        Six (fam A) (fun S => v (S.image e.symm)) x n := by
  obtain ⟨A,ha,_,e,fix,eq⟩ := rep F v (of_six h) h.six
  obtain ⟨ok,len⟩ := valid A ha
  refine ⟨A,ha,ok,len,e,fix,eq,?_⟩
  rw [← eq]
  exact transport e (inside fix) F v x n h

/-- Direct interface with no assumed representative. The final address
    really retrieves the legal row. No particular data table is assumed valid. -/
theorem indexed {F : Family} {v : Weight} {x : ℝ} {n : Nat} (h : Six F v x n)
    {t0 t1 t2 t3 t4 t5 t6 : Tree} {lo hi : Nat} (empty : [] ∈ t0.rows)
    (p1 : Layer t0 t1) (r1 : t1.ready 1) (p2 : Layer t1 t2) (r2 : t2.ready 2)
    (p3 : Layer t2 t3) (r3 : t3.ready 3) (p4 : Layer t3 t4) (r4 : t4.ready 4)
    (p5 : Layer t4 t5) (r5 : t5.ready 5) (p6 : Layer t5 t6)
    (last : Tree.audit 6 t6 lo hi = true) :
    ∃ A ∈ t6.rows, Question.legal A ∧ A.length = 6 ∧
      (∃ j, lo ≤ j ∧ j < hi ∧ t6.find j = some A) ∧
      ∃ e : Equiv.Perm Nat, fixes e ∧ send e F = fam A ∧
        Six (fam A) (fun S => v (S.image e.symm)) x n := by
  have valid := Tree.shape last
  have passed := six_layers empty p1 r1 p2 r2 p3 r3 p4 r4 p5 r5 p6 valid
  obtain ⟨A,ha,ok,len,out⟩ := representative h passed valid
  exact ⟨A,ha,ok,len,(Tree.readback last A ha).2,out⟩

end Prefix16
