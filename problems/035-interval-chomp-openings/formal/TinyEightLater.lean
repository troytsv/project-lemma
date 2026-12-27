import TinyEightLate
namespace Interval.Eight.Regular
variable {a g j w y z : Nat} {P : Board}

abbrev under (a y w:Nat) (P:Board) := ∀ i,i<6→((i<y ∧ P (a+i)) ↔ w.testBit i)

theorem read4_0 (b:Calm a g j P)
    (p1:¬P (a+1)) (p2:¬P (a+2)) (p3:¬P (a+3)) : under a 4 0 P := by
  intro i h
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b.gone,p1,p2,p3] <;> decide

theorem read4_6 (b:Calm a g j P)
    (p1:P (a+1)) (p2:P (a+2)) (p3:¬P (a+3)) : under a 4 6 P := by
  intro i h
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b.gone,p1,p2,p3] <;> decide

theorem read4_10 (b:Calm a g j P)
    (p1:P (a+1)) (p2:¬P (a+2)) (p3:P (a+3)) : under a 4 10 P := by
  intro i h
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b.gone,p1,p2,p3] <;> decide

theorem read4_12 (b:Calm a g j P)
    (p1:¬P (a+1)) (p2:P (a+2)) (p3:P (a+3)) : under a 4 12 P := by
  intro i h
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b.gone,p1,p2,p3] <;> decide

theorem read2_0 (b:Calm a g j P)
    (p1:¬P (a+1)) : under a 2 0 P := by
  intro i h
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b.gone,p1] <;> decide

theorem read5_30 (b:Calm a g j P)
    (p1:P (a+1)) (p2:P (a+2)) (p3:P (a+3)) (p4:P (a+4)) : under a 5 30 P := by
  intro i h
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b.gone,p1,p2,p3,p4] <;> decide

theorem read6_46 (b:Calm a g j P)
    (p1:P (a+1)) (p2:P (a+2)) (p3:P (a+3)) (p4:¬P (a+4)) (p5:P (a+5)) : under a 6 46 P := by
  intro i h
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b.gone,p1,p2,p3,p4,p5] <;> decide


set_option maxHeartbeats 950000
theorem later (lo:31≤a) (odd:a%2=1) (b:Calm a g j P)
    (r:a-5≤z) (u:z<a) (p:P z) :
    Play a 8 (mark a g) true (cut a 8 P z) := by
  have l:=b.stop
  have m:=b.mode
  have y4:tag a 4=4:=by simp [tag]
  have y2:tag a 2=2:=by simp [tag]
  have y5:tag a 5=5:=by simp [tag]
  have y6:tag a 6=13:=by unfold tag;rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  rcases b.near with ⟨h,k,n⟩|⟨h,k,n⟩|⟨h,k,n⟩|⟨h,k,n⟩|⟨h,k,n,t⟩
  · exact lateAllowed lo odd b r u p (by omega) (by omega) (by omega)
      (read4_0 b h k n) (fun _ _ _ _ e=>by rw [y4];exact e.1)
  · exact lateAllowed lo odd b r u p (by omega) (by omega) (by omega)
      (read4_6 b h k n) (fun _ _ _ _ e=>by rw [y4];exact e.2.1)
  · exact lateAllowed lo odd b r u p (by omega) (by omega) (by omega)
      (read4_10 b h k n) (fun _ _ _ _ e=>by rw [y4];exact e.2.2.1)
  · by_cases d:j≤a-5
    · exact lateAllowed lo odd b r u p (by omega) (by omega) (by omega)
        (read2_0 b h) (fun _ _ _ _ e=>by rw [y2];exact e.2.2.2.2.1)
    exact lateAllowed lo odd b r u p (by omega) (by omega) (by omega)
      (read4_12 b h k n) (fun _ _ eq _ e=>by
        rw [y4];exact e.2.2.2.1 (by have:=bounds lo j;omega))
  by_cases f:P (a+4)
  · exact lateAllowed lo odd b r u p (by omega) (by omega) (by omega)
      (read5_30 b h k n f) (fun _ _ _ _ e=>by rw [y5];exact e.2.2.2.2.2.1)
  exact lateAllowed lo odd b r u p (by omega) (by omega) (by omega)
    (read6_46 b h k n f (t.resolve_left f)) (fun _ _ _ _ e=>by rw [y6];exact e.2.2.2.2.2.2)

end Interval.Eight.Regular
