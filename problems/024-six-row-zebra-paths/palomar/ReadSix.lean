module

public import Central

@[expose] public section


namespace ReadSix

def journey (r c t : ℕ) (q : Fin t → Fin r × Fin c) : Prop :=
  Function.Injective q ∧ ∀ i j : Fin t, i.val+1=j.val →
      ((q i).1.val - ((q j).1.val : ℤ))^2 + ((q i).2.val - ((q j).2.val : ℤ))^2 = 13

def limit (n : ℕ) : ℕ :=
  if n < 14 then (#[0,1,1,2,5,26,31,36,41,48,56,62,68,74] : Array ℕ)[n]?.getD 0
  else if n%4=2 then 6*n-4 else 6*n-3

theorem agrees (n : ℕ) : limit n = ShortSix.longest n := by
  by_cases h : n < 14
  · interval_cases n <;> decide +kernel
  · have same : ShortSix.longest n = SixRow.bound n := by unfold ShortSix.longest; split <;> omega
    rw [same]
    simp [limit,h,SixRow.bound]

theorem sizes (n t : ℕ) :
    ((∃ q, journey 6 n t q) ↔ t ≤ limit n) ∧ ((∃ q, journey n 6 t q) ↔ t ≤ limit n) := by
  rw [agrees]
  exact ShortSix.either n t

def special {n : ℕ} (x : Fin 6 × Fin n) : Prop :=
  (x.1.val=2 ∨ x.1.val=3) ∨ ((x.1.val=1 ∨ x.1.val=4) ∧ x.2.val%4≥2)

theorem schedule (n : ℕ) (h : n%4=2) (q : Fin (6*n-4) → Fin 6 × Fin n)
    (p : journey 6 n (6*n-4) q) (i : Fin (6*n-4)) :
    special (q i) ↔ if i.val+1 ≤ 3*n-2 then (i.val+1)%2=0 else (i.val+1)%2=1 := by
  have eq (x : Fin 6 × Fin n) : special x ↔ SixCenter.tag x := by
    unfold special SixCenter.tag
    tauto
  rw [eq,SixCenter.shade h rfl (f:=q) p]
  split <;> omega

theorem middle (n : ℕ) (h : n%4=2) (q : Fin (6*n-4) → Fin 6 × Fin n)
    (p : journey 6 n (6*n-4) q) (i j : Fin (6*n-4)) (e : j.val=i.val+1) :
    special (q i) ∧ special (q j) ↔ i.val+1=3*n-2 := by
  rw [schedule n h q p,schedule n h q p]
  split_ifs <;> omega

theorem realized (n : ℕ) (hn : 10 ≤ n) (h : n%4=2) :
    ∃ q, journey 6 n (6*n-4) q := SixCenter.attained n hn h

#print axioms agrees
#print axioms sizes
#print axioms schedule
#print axioms middle
#print axioms realized
end ReadSix
