import NearLineMiddleProtectedTwoSpec
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem tEq (l : t≤k a c) (e : ∀ i, i<t → (Left a c P i ↔ Left a c Q i)) :
    T a P t=T a Q t := by
  apply popEq; intro z h d;obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨fun p=>((e i (by omega)).mp ⟨by omega,p⟩).2,fun p=>((e i (by omega)).mpr ⟨by omega,p⟩).2⟩

theorem lEq (e : ∀ i, Left a c P i ↔ Left a c Q i) : L a c P=L a c Q :=
  tEq (Nat.le_refl (k a c)) (fun i _=>e i)

theorem vEq (s : Size a c) (e : ∀ i, t≤i → (Right a c P i ↔ Right a c Q i)) :
    V a c P t=V a c Q t := by
  have := s.width; have := s.offset
  apply popEq; intro z h d;obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a+k a c≤z)
  have m : i<c-1 := by unfold k at *;omega
  exact ⟨fun p=>((e i (by omega)).mp ⟨m,p⟩).2,fun p=>((e i (by omega)).mpr ⟨m,p⟩).2⟩

theorem fEq (s : Size a c) (e : ∀ i, Right a c P i ↔ Right a c Q i) : F a c P=F a c Q :=
  vEq (t:=0) s (fun i _=>e i)

theorem tAll (l : t≤k a c) (e : ∀ i, Left a c P i → i<t) : T a P t=L a c P := by
  unfold T L
  rw [Gap.add _ (r:=2*a+k a c) (j:=2*a+t) (by omega) (by omega),pop0 (l:=2*a+t) (by
    intro z m n p;obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤z)
    have := e i ⟨by omega,p⟩;omega),Nat.add_zero]

theorem vAll (s : Size a c) (e : ∀ i, Right a c P i → t≤i) : V a c P t=F a c P := by
  have := s.width;have := s.offset
  by_cases d : t≤c-1
  · unfold V F
    rw [Gap.add _ (l:=2*a+k a c) (j:=2*a+k a c+t) (by omega) (by unfold k;omega),pop0 (l:=2*a+k a c) (by
      intro z m n p;obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le m
      have := e i ⟨by omega,p⟩;omega),Nat.zero_add]
  unfold V F
  rw [pop0 (by intro z m n;unfold k at *;omega),pop0 (by
    intro z m n p;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le m
    have := e i ⟨by unfold k at *;omega,p⟩;unfold k at *;omega)]

theorem tPoint (v : t≤k a c) (e : T a P t≠0) : ∃ i, Left a c P i ∧ i<t := by
  obtain ⟨z,l,r,p⟩ := popPoint e;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  exact ⟨i,⟨by omega,p⟩,by omega⟩

theorem vPoint (s : Size a c) (e : V a c P t≠0) : ∃ i, Right a c P i ∧ t≤i := by
  have := s.width;have := s.offset
  obtain ⟨z,l,r,p⟩ := popPoint e;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k a c≤z)
  exact ⟨i,⟨by unfold k at *;omega,p⟩,by omega⟩

theorem leftMin (e : L a c P≠0) : ∃ b, First a c P b := by
  obtain ⟨z,l,r,p,m⟩ := popMin e;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  exact ⟨i,⟨by omega,p⟩,fun _ q=>Nat.le_of_not_gt (fun h=>m _ (by omega) (by omega) q.2)⟩

theorem leftMax (e : L a c P≠0) : ∃ b, Left a c P b ∧ ∀ i, Left a c P i → i≤b := by
  obtain ⟨z,l,r,p,m⟩ := maxPoint e;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  exact ⟨i,⟨by omega,p⟩,fun _ q=>Nat.le_of_not_gt (fun h=>m _ (by omega) (by have := q.1;omega) q.2)⟩

theorem rightMin (s : Size a c) (e : F a c P≠0) :
    ∃ b, Right a c P b ∧ ∀ i, Right a c P i → b≤i := by
  have := s.width;have := s.offset
  obtain ⟨z,l,r,p,m⟩ := popMin e;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  exact ⟨i,⟨by unfold k at *;omega,p⟩,
    fun _ q=>Nat.le_of_not_gt (fun h=>m _ (by omega) (by omega) q.2)⟩

theorem rightMax (s : Size a c) (e : F a c P≠0) :
    ∃ b, Right a c P b ∧ ∀ i, Right a c P i → i≤b := by
  have := s.width;have := s.offset
  obtain ⟨z,l,r,p,m⟩ := maxPoint e;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  exact ⟨i,⟨by unfold k at *;omega,p⟩,fun _ q=>Nat.le_of_not_gt
    (fun h=>m _ (by omega) (by have := q.1;unfold k at *;omega) q.2)⟩
end
end NearPass.Two
