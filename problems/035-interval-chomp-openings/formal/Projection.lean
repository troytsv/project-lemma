import Play

namespace Interval

def slide (b : Nat) (U P : Board) : Board := fun i => U i ∧ P (b+i)
def free (b : Nat) (U : Board) (x : Nat) := ∃ i, U i ∧ x=b+i
def early (a c : Nat) (J : Mark) (b : Nat) (U P : Board) : Prop :=
  J P ∨ ∃ x, ¬free b U x ∧ goodAt a c J P x

/-- I is a family of physical positions with the prefix and frozen points intact.
   Only the exact existence test for an early win enters the projected game. -/
structure Gate (a c : Nat) (J : Mark) (b : Nat) (U : Board) (K I : Mark) : Prop where
  step : ∀ P, I P → ∀ i, U i → P (b+i) → I (cut a c P (b+i))
  test : ∀ P, I P → (early a c J b U P ↔ K (slide b U P))

variable {a c b x : Nat} {P U : Board} {I J K : Mark}

theorem shifted (a c b i : Nat) (U P : Board) :
    slide b U (cut a c P (b+i)) = cut a c (slide b U P) i := by
  funext y; apply propext
  unfold slide cut D
  rw [and_assoc]
  exact and_congr_right (fun _ => and_congr_right (fun _ => by omega))

theorem dropSize (a c : Nat) (h : P x) (n : Nat) (v : x<n) :
    count (cut a c P x) n < count P n :=
  size_down (fun _ u => u.1) h (fun u => u.2 (.inl rfl)) n v

theorem separate (a c b : Nat) (P U : Board) (J : Mark) :
    Loss a c J P ↔ ¬early a c J b U P ∧ ¬∃ i, U i ∧ goodAt a c J P (b+i) := by
  rw [recursion]
  constructor
  · rintro ⟨n,f⟩
    exact ⟨fun w => w.elim n (fun ⟨x,_,u⟩ => f ⟨x,u⟩),fun ⟨i,_,u⟩ => f ⟨_,u⟩⟩
  · rintro ⟨n,f⟩
    refine ⟨fun w => n (.inl w),?_⟩
    rintro ⟨x,u⟩
    by_cases e : free b U x
    · obtain ⟨i,h,rfl⟩ := e
      exact f ⟨i,h,u⟩
    exact n (.inr ⟨x,e,u⟩)

theorem Gate.equiv (g : Gate a c J b U K I) (h : I P) (fin : bounded P) :
    Loss a c J P ↔ Loss a c K (slide b U P) := by
  obtain ⟨n,hb⟩ := fin
  induction hs : count P n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    rw [separate a c b P U J, g.test P h, recursion]
    apply and_congr_right
    intro _
    apply not_congr
    apply exists_congr
    intro i
    unfold goodAt
    change (_ ∧ P (b+i) ∧ _) ↔ (U i ∧ P (b+i)) ∧ _
    rw [and_assoc]
    apply and_congr_right
    intro u
    apply and_congr_right
    intro p
    rw [← shifted]
    exact ih _ (hs ▸ dropSize a c p n (hb _ p)) (g.step _ h i u p)
      (fun y d => hb y d.1) rfl

/-- At the root no boundedness assumption is necessary. -/
theorem Gate.moves (g : Gate a c J b U K I) (h : I P) (n : ¬K (slide b U P)) :
    goodAt a c J P x ↔ ∃ i, x=b+i ∧ goodAt a c K (slide b U P) i := by
  constructor
  · intro e
    have w : free b U x := by
      apply Classical.byContradiction
      intro f
      exact n ((g.test _ h).mp (.inr ⟨x,f,e⟩))
    obtain ⟨i,u,rfl⟩ := w
    refine ⟨i,rfl,⟨u,e.1⟩,?_⟩
    rw [← shifted]
    exact (g.equiv (g.step _ h i u e.1) (cutBound ..)).mp e.2
  · rintro ⟨i,rfl,⟨u,p⟩,v⟩
    rw [← shifted] at v
    exact ⟨p,(g.equiv (g.step _ h i u p) (cutBound ..)).mpr v⟩

theorem Gate.full (g : Gate a c J b U K I) (h : I P) (n : ¬K U)
    (u : ∀ i, U i → P (b+i)) (x : Nat) :
    goodAt a c J P x ↔ ∃ i, x=b+i ∧ goodAt a c K U i := by
  have eq : slide b U P = U := by
    funext i; apply propext
    exact ⟨fun k => k.1, fun k => ⟨k,u _ k⟩⟩
  rw [g.moves h (eq.symm ▸ n),eq]

end Interval

