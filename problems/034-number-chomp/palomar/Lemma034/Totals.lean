module

public import Init

@[expose] public section

/- Finite sums with all ranges half open. All properties follow by induction. -/


namespace Chomp.Box

def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tot n f + f n

open Classical in
noncomputable def fee (p : Prop) (x : Nat) := if p then x else 0
noncomputable def one (p : Prop) := fee p 1
noncomputable def num (n : Nat) (p : Nat → Prop) := tot n fun i => one (p i)

variable {a b i j m n s : Nat} {p q : Prop} {f g : Nat → Nat} {A B : Nat → Prop}

@[simp] theorem yes (e : p) (a : Nat) : fee p a = a := ite_eq_left e
@[simp] theorem no (e : ¬p) (a : Nat) : fee p a = 0 := ite_eq_right e
@[simp] theorem hit (e : p) : one p = 1 := yes e _
@[simp] theorem miss (e : ¬p) : one p = 0 := no e _
theorem cost_le (p : Prop) (a : Nat) : fee p a ≤ a := by
  by_cases h : p <;> simp [h]
theorem unit_le (p : Prop) : one p ≤ 1 := cost_le p _
theorem le_one (e : p → q) : one p ≤ one q := by
  by_cases h : p
  · rw [hit h,hit (e h)]; omega
  · rw [miss h]; omega
theorem or_one (e : p → q ∨ r) : one p ≤ one q + one r := by
  by_cases h : p
  · rcases e h with hq|hr
    · rw [hit hq]; have := unit_le p; omega
    · rw [hit hr]; have := unit_le p; omega
  · rw [miss h]; omega
theorem fee_zero (p : Prop) : fee p 0 = 0 := by have := cost_le p 0; omega
theorem fee_one (p : Prop) (a : Nat) : fee p a = one p * a := by
  by_cases h : p <;> simp [h]

theorem mono (e : ∀ i, i < n → f i ≤ g i) : tot n f ≤ tot n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i hi => e i (by omega)) (e n (by omega))

theorem same (e : ∀ i, i < n → f i = g i) : tot n f = tot n g :=
  Nat.le_antisymm (mono fun i h => Nat.le_of_eq (e i h)) (mono fun i h => Nat.le_of_eq (e i h).symm)

theorem uniform (n a : Nat) : tot n (fun _ => a) = n*a := by
  induction n with
  | zero => simp only [tot,Nat.zero_mul]
  | succ n ih => rw [tot,ih,Nat.succ_mul]

theorem plus (n : Nat) (f g : Nat → Nat) :
    tot n (fun i => f i + g i) = tot n f + tot n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot,ih]; omega

theorem times (n : Nat) (f : Nat → Nat) (a : Nat) :
    tot n (fun i => f i * a) = tot n f * a := by
  induction n with
  | zero => simp only [tot,Nat.zero_mul]
  | succ n ih => simp only [tot,ih,Nat.add_mul]

theorem swap (m n : Nat) (v : Nat → Nat → Nat) :
    (tot m fun i => tot n (v i)) = tot n fun j => tot m fun i => v i j := by
  induction m with
  | zero => simp only [tot,uniform,Nat.mul_zero]
  | succ m ih => simp only [tot,ih,plus]

theorem pad (e : m ≤ n) (z : ∀ i, m ≤ i → i < n → f i = 0) :
    tot n f = tot m f := by
  induction n with
  | zero => have h : m = 0 := by omega
            rw [h]
  | succ n ih =>
    by_cases h : m = n+1
    · rw [h]
    rw [tot,z n (by omega) (by omega),Nat.add_zero,ih (by omega)]
    exact fun i a b => z i a (by omega)

theorem piece (hi : i < n) (f : Nat → Nat) : f i ≤ tot n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tot]
    by_cases e : i = n
    · rw [e]; omega
    have := ih (by omega)
    omega

theorem uniqueSum (hi : i < n) (e : ∀ j, j < n → j ≠ i → f j = 0) :
    tot n f = f i := by
  rw [pad (show i+1 ≤ n by omega) (f:=f) (fun j hj b => e j b (by omega)),tot]
  have z : tot i f = tot i (fun _ => 0) := same fun j hj => e j (by omega) (by omega)
  rw [z,uniform,Nat.mul_zero,Nat.zero_add]

theorem singleton_le (u : ∀ i, i < n → A i → ∀ j, j < n → A j → i = j)
    (v : ∀ i, i < n → A i → f i ≤ a) :
    (tot n fun i => fee (A i) (f i)) ≤ a := by
  by_cases e : ∃ i, i < n ∧ A i
  · obtain ⟨i,h,p⟩ := e
    rw [uniqueSum h,yes p]
    · exact v i h p
    · intro j hj ne
      exact no (fun q => ne (u j hj q i h p)) _
  · have t : (tot n fun i => fee (A i) (f i)) = tot n fun _ => 0 :=
      same fun i h => no (fun p => e ⟨i,h,p⟩) _
    rw [t,uniform,Nat.mul_zero]; omega

/-- An injection of the positive weights into slots which cover their costs. -/
theorem allocate (R : Nat → Nat → Prop)
    (cover : ∀ i, i < m → 0 < f i → ∃ j, j < n ∧ R i j)
    (cap : ∀ j, j < n → ∀ i, i < m → R i j → f i ≤ g j)
    (uniq : ∀ j, j < n → ∀ i, i < m → R i j → ∀ k, k < m → R k j → i = k) :
    tot m f ≤ tot n g := by
  let z (i j : Nat) := fee (R i j) (f i)
  calc
    _ ≤ (tot m fun i => tot n (z i)) := by
      apply mono
      intro i hi
      by_cases e : 0 < f i
      · obtain ⟨j,hj,q⟩ := cover i hi e
        have := piece hj (z i)
        rwa [show z i j = f i from yes q _] at this
      · omega
    _ = _ := swap m n z
    _ ≤ _ := mono fun j h => singleton_le (uniq j h) (cap j h)

theorem count_le (e : ∀ i, i < n → A i → B i) : num n A ≤ num n B :=
  mono fun i h => le_one (e i h)

theorem union_le (e : ∀ i, i < n → A i → B i ∨ C i) :
    num n A ≤ num n B + num n C := by
  unfold num
  rw [← plus]
  exact mono fun i h => or_one (e i h)

theorem inject (R : Nat → Nat → Prop)
    (cover : ∀ i, i < m → A i → ∃ j, j < n ∧ B j ∧ R i j)
    (uniq : ∀ j, j < n → B j → ∀ i, i < m → A i → R i j →
      ∀ k, k < m → A k → R k j → i = k) :
    num m A ≤ num n B := by
  apply allocate (fun i j => A i ∧ B j ∧ R i j)
  · intro i h t
    by_cases e : A i
    · obtain ⟨j,hj,p,q⟩ := cover i h e
      exact ⟨j,hj,e,p,q⟩
    · rw [miss e] at t; omega
  · rintro j _ i _ ⟨p,q,_⟩
    rw [hit p,hit q]; omega
  · rintro j h i hi ⟨p,q,l⟩ k hk ⟨u,_,w⟩
    exact uniq j h q i hi p l k hk u w

theorem all (n : Nat) : num n (fun _ => True) = n := by
  unfold num
  simp only [hit trivial,uniform,Nat.mul_one]

theorem room (R : Nat → Nat → Prop)
    (cover : ∀ i, i < m → A i → ∃ j, j < n ∧ R i j)
    (uniq : ∀ j, j < n → ∀ i, i < m → A i → R i j →
      ∀ k, k < m → A k → R k j → i = k) :
    num m A ≤ n := by
  calc
    _ ≤ num n (fun _ => True) := by
      apply inject R
      · intro i hi a
        obtain ⟨j,hj,u⟩ := cover i hi a
        exact ⟨j,hj,trivial,u⟩
      · exact fun j hj _ => uniq j hj
    _ = _ := all n

theorem splitNum (n : Nat) (A B : Nat → Prop) :
    num n (fun i => A i ∧ B i) + num n (fun i => A i ∧ ¬B i) = num n A := by
  unfold num
  rw [← plus]; apply same; intro i _
  by_cases h : A i
  · by_cases l : B i <;> simp [h,l]
  · simp [h]

theorem splitAll (n : Nat) (A : Nat → Prop) :
    num n A + num n (fun i => ¬A i) = n := by
  have v := splitNum n (fun _ => True) A
  simpa only [true_and,all] using v

theorem interval (e : m+s ≤ n) :
    num n (fun i => m ≤ i ∧ i < m+s) = s := by
  apply Nat.le_antisymm
  · exact room (fun i j => j = i-m) (fun i _ h => ⟨i-m,by omega,rfl⟩)
      (fun j _ i _ _ _ k _ _ _ => by omega)
  · apply Nat.le_trans (Nat.le_of_eq (all s).symm)
    apply inject (fun i j => j = m+i)
    · intro i hi _
      exact ⟨m+i,by omega,⟨by omega,by omega⟩,rfl⟩
    · intro j _ _ i _ _ h k _ _ l
      omega

end Chomp.Box
