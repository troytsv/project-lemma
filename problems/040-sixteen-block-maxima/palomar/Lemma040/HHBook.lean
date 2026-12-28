module

public import Lemma040.HHRoute
public import Lemma040.APMain

@[expose] public section

namespace Heavy16.Price
open Cov.PreJoin
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Apply the complete prefix to any tested six, even without ambient weights. -/
theorem six_in_book {F : Family} {v : Weight} {x : ℝ} (p : Six F v x 11) :
    ∃ row e i, row ∈ Book.r6 ∧ Question.legal row ∧ row.length = 6 ∧
      i < 1225 ∧ Book.t6.find i = some row ∧ Book.r6[i]? = some row ∧
      Prefix16.fixes e ∧ Prefix16.send e F = Prefix16.fam row ∧
      Six (Prefix16.fam row) (fun S => v (S.image e.symm)) x 11 := by
  obtain ⟨root, ⟨_,s1,s2,s3,s4,s5,s6⟩, p1,p2,p3,p4,p5,p6⟩ :=
    Cov.PreJoin.All.application
  have empty : ([] : List Nat) ∈ Book.t0.rows := by
    rw [root]
    exact List.mem_singleton.mpr rfl
  obtain ⟨r,mem,ok,len,⟨i,_,hi,hit⟩,e,fix,eq,pull⟩ :=
    Prefix16.indexed p (t0 := Book.t0) (t1 := Book.t1) (t2 := Book.t2) (t3 := Book.t3)
      (t4 := Book.t4) (t5 := Book.t5) (t6 := Book.t6) (lo := 0) (hi := 1225) empty
      p1 s1.full.1 p2 s2.full.1 p3 s3.full.1 p4 s4.full.1 p5 s5.full.1 p6 s6.valid
  have listed : r ∈ Book.r6 :=
    Eq.mp (congrArg (fun L : List (List Nat) => r ∈ L) s6.stream) mem
  exact ⟨r,e,i,listed,ok,len,hi,hit,(s6.fetch hit).2.2.1,fix,eq,pull⟩

/-- The actual ordered lookup for the fixed eleven. Both Six statements
    use the same cutoff and the same mass under the indicated permutation. -/
theorem book_head {A J : Family} {w v : Weight} (h : Scaled A w v) (j : Eleven A J v) :
    ∃ F x row e i, Head J F v ∧ Six F v x 11 ∧
      row ∈ Book.r6 ∧ Question.legal row ∧ row.length = 6 ∧
      i < 1225 ∧ Book.t6.find i = some row ∧ Book.r6[i]? = some row ∧
      Prefix16.fixes e ∧ Prefix16.send e F = Prefix16.fam row ∧
      Six (Prefix16.fam row) (fun S => v (S.image e.symm)) x 11 := by
  obtain ⟨F,x,f,p⟩ := select_head h j
  obtain ⟨r,e,i,out⟩ := six_in_book p
  exact ⟨F,x,r,e,i,f,p,out⟩

/-- Short interface when no address or matrix data are needed downstream. -/
theorem head_row {A J : Family} {w v : Weight} (h : Scaled A w v) (j : Eleven A J v) :
    ∃ F e row, Head J F v ∧ F.card = 6 ∧
      row ∈ Book.r6 ∧ Question.legal row ∧ row.length = 6 ∧
      Prefix16.fixes e ∧ Prefix16.send e F = Prefix16.fam row := by
  obtain ⟨F,_,r,e,_,f,p,mem,ok,len,_,_,_,fix,eq,_⟩ := book_head h j
  exact ⟨F,e,r,f,p.six,mem,ok,len,fix,eq⟩

end Heavy16.Price
