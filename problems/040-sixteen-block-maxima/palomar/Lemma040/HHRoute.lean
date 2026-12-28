module

public import Lemma040.HHHead
public import Lemma040.PLRoute

@[expose] public section

namespace Heavy16.Price
open Cov.PreJoin Road
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The six come from the given eleven before any relabeling. A checked
    end slice gives an address in its ordered stream for these same six. -/
theorem indexed_head {A J : Family} {w v : Weight} (h : Scaled A w v) (j : Eleven A J v)
    {t0 t1 t2 t3 t4 t5 t6 : Tree} {lo hi : Nat} (empty : [] ∈ t0.rows)
    (p1 : Layer t0 t1) (r1 : t1.ready 1) (p2 : Layer t1 t2) (r2 : t2.ready 2)
    (p3 : Layer t2 t3) (r3 : t3.ready 3) (p4 : Layer t3 t4) (r4 : t4.ready 4)
    (p5 : Layer t4 t5) (r5 : t5.ready 5) (p6 : Layer t5 t6)
    (last : Tree.audit 6 t6 lo hi = true) :
    ∃ F x row e i, Head J F v ∧ Six F v x 11 ∧
      row ∈ t6.rows ∧ Question.legal row ∧ row.length = 6 ∧
      lo ≤ i ∧ i < hi ∧ t6.find i = some row ∧
      Prefix16.fixes e ∧ Prefix16.send e F = Prefix16.fam row ∧
      Six (Prefix16.fam row) (fun S => v (S.image e.symm)) x 11 := by
  obtain ⟨F,x,f,p⟩ := select_head h j
  obtain ⟨r,mem,ok,len,⟨i,li,ih,hit⟩,e,fix,eq,pull⟩ :=
    Prefix16.indexed p empty p1 r1 p2 r2 p3 r3 p4 r4 p5 r5 p6 last
  exact ⟨F,x,r,e,i,f,p,mem,ok,len,li,ih,hit,fix,eq,pull⟩

end Heavy16.Price
