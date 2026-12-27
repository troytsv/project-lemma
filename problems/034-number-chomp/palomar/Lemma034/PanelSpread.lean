module

public import Lemma034.PanelMain

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

theorem unused {v : Nat → Nat → Prop} (n : Nat) (n0 : 3*(t+1)<n)
    (little : ∀ i, i<N → H i → num n (v i)≤3) (s : num N H≤t+1) :
    ∃ k, k<n ∧ ∀ i, i<N → H i → ¬v i k := by
  let f := fun i k => Box.one (H i ∧ v i k)
  have bound : (tot N fun i => tot n (f i)) ≤ (num N H)*3 := by
    unfold num
    rw [← Box.times]
    apply Box.mono
    intro i l
    by_cases h : H i
    · simp only [f,h,true_and,Box.hit trivial,Nat.one_mul]
      exact little i l h
    simp only [f,h,false_and,Box.miss,not_false_eq_true,uniform,Nat.mul_zero,Nat.zero_mul]
    exact Nat.le_refl _
  apply Classical.byContradiction
  intro e
  have card : (tot n fun _ => 1) ≤ (tot n fun k => tot N fun i => f i k) := by
    apply Box.mono
    intro k l
    have g : ∃ i, i<N ∧ H i ∧ v i k := by
      apply Classical.byContradiction
      exact fun w => e ⟨k,l,fun i b c d => w ⟨i,b,c,d⟩⟩
    obtain ⟨i,b,c,d⟩ := g
    have u := Box.piece b (fun i => f i k)
    unfold f at u
    rw [Box.hit (show H i ∧ v i k from ⟨c,d⟩)] at u
    exact u
  rw [Box.swap] at bound
  rw [Box.uniform,Nat.mul_one] at card
  omega

def diffAt (S : Pool) (f g : Nat → Nat) (i j : Nat) :=
  ¬(above S (f j) i ↔ above S (g j) i)

def Spread (S : Pool) (m N t : Nat) (D : Bool → Pool) :=
  ∀ x, trigger S m N x → ∀ l, sideMoves S m l → l.length≤3 →
    ∀ b, ∃ (n : Nat) (f g : Nat → Nat), 3*(t+1)<n ∧
     (∀ j, j<n → D b (f j) ∧ f j≠x ∧ f j∉l ∧ D b (g j) ∧ g j≠x ∧ g j∉l ∧
       num N (rest S m x l none (f j))%2 ≠ num N (rest S m x l none (g j))%2) ∧
     ∀ i, i<N → spill S m S i → num n (diffAt S f g i)≤3

theorem thin (S : Pool) (m N x p : Nat) (l : List Nat) (H : Pool) :
    num N (fun i => rest S m x l none p i ∧ H i) + num N (rest S m x l H p)
        = num N (rest S m x l none p) := by
  have e : num N (rest S m x l H p)=
      num N (fun i => rest S m x l none p i ∧ ¬H i) := by
    apply counted
    intro i _
    simp only [rest,outstanding,none,not_false_eq_true,and_true]
    exact ⟨fun t => ⟨⟨⟨t.1.1,t.1.2.1,t.1.2.2.1⟩,t.2⟩,t.1.2.2.2⟩,
      fun t => ⟨⟨t.1.1.1,t.1.1.2.1,t.1.1.2.2,t.2⟩,t.1.2⟩⟩
  rw [e]
  exact splitNum N _ H

end Chomp.Fence
