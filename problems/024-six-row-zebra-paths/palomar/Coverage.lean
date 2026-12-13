module

public import Literal
public import Caps21
public import Caps26

@[expose] public section


namespace Caps
open Strip Zebra

def target (n : ℕ) := if n % 4 = 2 then 6*n-4 else 6*n-3

theorem starter (b : ℕ) (lo : 20 ≤ b) (hi : b ≤ 31) :
    ∃ xs, Fits b (1,0) xs ∧ xs.length + 1 = target b := by
  interval_cases b
  · exact ⟨tail20,seed,by decide⟩
  · exact ⟨tail21,fit21⟩
  · exact ⟨tail22,fit22⟩
  · exact ⟨tail23,fit23⟩
  · exact ⟨tail24,fit24⟩
  · exact ⟨tail25,fit25⟩
  · exact ⟨tail26,fit26⟩
  · exact ⟨tail27,fit27⟩
  · exact ⟨tail28,fit28⟩
  · exact ⟨tail29,fit29⟩
  · exact ⟨tail30,fit30⟩
  · exact ⟨tail31,fit31⟩

theorem construction (n : ℕ) (hn : 20 ≤ n) : HasZebraPath 6 n (target n) := by
  let b := 20 + (n-20)%12
  let q := (n-20)/12
  have e : b + 12*q = n := by unfold b q; omega
  have d : 20 ≤ b := by unfold b; omega
  obtain ⟨xs,hp,hl⟩ := starter b d (by unfold b; omega)
  have hb : (b + 12*q)%4 = b%4 := by omega
  have ht : target b + 72*q = target (b+12*q) := by
    unfold target
    rw [hb]
    split <;> omega
  have proof := extend_board hp hl q
  rw [ht,e] at proof
  exact proof

theorem attained (n : ℕ) (hn : 20 ≤ n) :
    ∃ f : Fin (if n % 4 = 2 then 6*n-4 else 6*n-3) → Fin 6 × Fin n,
      Function.Injective f ∧ ∀ i j, i.val + 1 = j.val →
        (((f i).1.val : ℤ) - (f j).1.val)^2 +
        (((f i).2.val : ℤ) - (f j).2.val)^2 = 13 :=
  (Physical.sameDomain 6 n (target n)).mpr (construction n hn)

theorem sharp (n m : ℕ) (hn : 20 ≤ n) (r : n % 4 ≠ 2) :
    (∃ f : Fin m → Fin 6 × Fin n, Function.Injective f ∧
      ∀ i j, i.val + 1 = j.val →
        (((f i).1.val : ℤ) - (f j).1.val)^2 +
        (((f i).2.val : ℤ) - (f j).2.val)^2 = 13) ↔ m ≤ 6*n-3 := by
  rw [show (∃ f : Fin m → Fin 6 × Fin n, Function.Injective f ∧
      ∀ i j, i.val + 1 = j.val →
        (((f i).1.val : ℤ) - (f j).1.val)^2 +
        (((f i).2.val : ℤ) - (f j).2.val)^2 = 13) ↔
        HasZebraPath 6 n m from Physical.sameDomain _ _ _]
  constructor
  · intro h
    have b := Six.upper (by omega) h
    omega
  · intro h
    obtain ⟨f,hf⟩ := construction n hn
    exact ⟨_,path_shorten (show m ≤ target n by simpa [target,r] using h) hf⟩

#check attained
#check sharp
#print axioms starter
#print axioms construction
#print axioms attained
#print axioms sharp
end Caps
