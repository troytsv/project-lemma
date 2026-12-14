module

public import Parity

@[expose] public section


namespace AllBoards

theorem six_rows (n m : ℕ) (hn : 20 ≤ n) :
    (∃ f : Fin m → Fin 6 × Fin n, Function.Injective f ∧
      ∀ i j, i.val + 1 = j.val →
        (((f i).1.val : ℤ) - (f j).1.val)^2 +
        (((f i).2.val : ℤ) - (f j).2.val)^2 = 13) ↔
      m ≤ (if n % 4 = 2 then 6*n-4 else 6*n-3) :=
  (Physical.sameDomain 6 n m).trans (Zebra.Six.exact_all n m hn)

theorem six_columns (n m : ℕ) (hn : 20 ≤ n) :
    (∃ f : Fin m → Fin n × Fin 6, Function.Injective f ∧
      ∀ i j, i.val + 1 = j.val →
        (((f i).1.val : ℤ) - (f j).1.val)^2 +
        (((f i).2.val : ℤ) - (f j).2.val)^2 = 13) ↔
      m ≤ (if n % 4 = 2 then 6*n-4 else 6*n-3) :=
  (Physical.transpose n 6 m).trans (six_rows n m hn)

theorem zero_mod_four (k : ℕ) :
    Physical.existsPath 6 (20+4*k) (117+24*k) ∧
    ¬ Physical.existsPath 6 (20+4*k) (118+24*k) := by
  have ok (m : ℕ) : Physical.existsPath 6 (20+4*k) m ↔ m ≤ 117+24*k := by
    have t : Physical.existsPath 6 (20+4*k) m ↔
        m ≤ (if (20+4*k)%4=2 then 6*(20+4*k)-4 else 6*(20+4*k)-3) :=
      six_rows _ _ (by omega)
    rw [t]
    split <;> omega
  rw [ok,ok]
  omega

theorem two_mod_four (k : ℕ) :
    Physical.existsPath 6 (22+4*k) (128+24*k) ∧
    ¬ Physical.existsPath 6 (22+4*k) (129+24*k) := by
  have ok (m : ℕ) : Physical.existsPath 6 (22+4*k) m ↔ m ≤ 128+24*k := by
    have t : Physical.existsPath 6 (22+4*k) m ↔
        m ≤ (if (22+4*k)%4=2 then 6*(22+4*k)-4 else 6*(22+4*k)-3) :=
      six_rows _ _ (by omega)
    rw [t]
    split <;> omega
  rw [ok,ok]
  omega

theorem sizes : (Zebra.Six.marked 20).card = 60 ∧ (Zebra.Six.marked 22).card = 64 := by
  decide +kernel

/-- A five-square induced path. The cover has one color, and five beats twice its size. -/
def square (i : Fin 5) : Zebra.Cell 6 9 :=
  (#[(1,0),(4,2),(1,4),(4,6),(1,8)] : Array (Zebra.Cell 6 9))[i.val]?.getD (0,0)

def T : Finset (Fin 5) := {1,3}

theorem single_color :
    Function.Injective square ∧
    Zebra.IsPath Zebra.Move square ∧
    (∀ i j, Zebra.Move (square i) (square j) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ i j, Zebra.Move (square i) (square j) → (i ∈ T ∨ j ∈ T) ∧
      Zebra.Six.color (square i) + Zebra.Six.color (square j) = 1) ∧
    (∀ i ∈ T, Zebra.Six.color (square i) = 0) ∧
    (∀ i : Fin 5, i ∈ T ↔ i.val % 2 = 1) ∧
    5 = 2*T.card+1 := by
  unfold Zebra.IsPath Function.Injective
  decide +kernel

theorem sharp_sample :
    IsGreatest {m | ∃ f : Fin m → Fin 5, Zebra.IsPath (fun i j => Zebra.Move (square i) (square j)) f} 5 := by
  refine ⟨⟨id,Function.injective_id,single_color.2.1.2⟩,?_⟩
  rintro m ⟨f,h⟩
  simpa using Fintype.card_le_of_injective f h.1

set_option pp.funBinderTypes true in
#check six_rows
set_option pp.funBinderTypes true in
#check six_columns
#print axioms six_rows
#print axioms six_columns
#print axioms zero_mod_four
#print axioms two_mod_four
#print axioms sizes
#print axioms single_color
#print axioms sharp_sample
end AllBoards
