module

public import Lemma040.HCClose
public import Lemma040.APMain

@[expose] public section

namespace Heavy16.Certificate
open Cov.PreJoin
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Read the actual row at its address. Neither the address nor the row is an input.
    The tested six and its weights move together. -/
theorem at_book {F : Family} {v : Weight} {x : ℝ} {n : Nat} (test : Six F v x n) :
    ∃ row e i, row ∈ Book.r6 ∧ Question.legal row ∧ row.length = 6 ∧
      i < 1225 ∧ Book.t6.find i = some row ∧ Book.r6[i]? = some row ∧
      Prefix16.fixes e ∧ Prefix16.send e F = Prefix16.fam row ∧
      Six (Prefix16.fam row) (fun S => v (S.image e.symm)) x n := by
  obtain ⟨root, ⟨_,s1,s2,s3,s4,s5,s6⟩, p1,p2,p3,p4,p5,p6⟩ :=
    Cov.PreJoin.All.application
  have empty : ([] : List Nat) ∈ Book.t0.rows := by
    rw [root]
    exact List.mem_singleton.mpr rfl
  obtain ⟨r,mem,ok,len,⟨i,_,hi,hit⟩,e,fix,eq,pull⟩ :=
    Prefix16.indexed test (t0 := Book.t0) (t1 := Book.t1) (t2 := Book.t2) (t3 := Book.t3)
      (t4 := Book.t4) (t5 := Book.t5) (t6 := Book.t6) (lo := 0) (hi := 1225) empty
      p1 s1.full.1 p2 s2.full.1 p3 s3.full.1 p4 s4.full.1 p5 s5.full.1 p6 s6.valid
  have listed : r ∈ Book.r6 :=
    Eq.mp (congrArg (fun L : List (List Nat) => r ∈ L) s6.stream) mem
  exact ⟨r,e,i,listed,ok,len,hi,hit,(s6.fetch hit).2.2.1,fix,eq,pull⟩

end Heavy16.Certificate
