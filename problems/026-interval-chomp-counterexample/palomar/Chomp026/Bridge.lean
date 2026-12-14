module

@[expose] public section

/- Positive-board formulation. No imports or axioms about the classifier. -/
namespace Six

def generated (a c n : Nat) : Prop :=
  ∃ l : List Nat, l.sum = n ∧ ∀ g ∈ l, a ≤ g ∧ g ≤ 2*a-c

def initial (a c : Nat) : Nat → Prop := fun z => z ≠ 0 ∧ generated a c z

def cuts (a c x z : Nat) : Prop := ∃ d, z = x+d ∧ generated a c d

def move (a c x : Nat) (s : Nat → Prop) := fun z => s z ∧ ¬cuts a c x z

def losing (a c : Nat) : Nat → (Nat → Prop) → Prop
  | 0, s => ∀ x, ¬s x
  | n+1, s => ∀ x, s x → ∃ y, move a c x s y ∧
      losing a c n (move a c y (move a c x s))

def wins (a c x : Nat) : Prop :=
  initial a c x ∧ ∃ n, losing a c n (move a c x (initial a c))

def conjecture : Prop :=
  ∀ c : Nat, 1 ≤ c → ∃ cutoff : Nat, ∀ a : Nat, cutoff < a →
    ((∃ x, wins a c x) ↔ a%2=1 ∧ c%2=1)

theorem intervals (a : Nat) (ha : 11 ≤ a) (n : Nat) :
    generated a 6 n ↔ n=0 ∨ (a≤n ∧ n≤2*a-6) ∨ 2*a≤n := by
  constructor
  · rintro ⟨l, rfl, hl⟩
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx := hl x (by simp)
      have ht := ih (fun g hg => hl g (by simp [hg]))
      rw [List.sum_cons]
      omega
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro (rfl | h | h)
      · exact ⟨[], by simp⟩
      · exact ⟨[n], by simpa using h⟩
      by_cases b : n < 3*a
      · let x := min (2*a-6) (n-a)
        have hx : a ≤ x ∧ x ≤ 2*a-6 := by unfold x; omega
        have hy : a ≤ n-x ∧ n-x ≤ 2*a-6 := by unfold x; omega
        refine ⟨[x,n-x], by simp; omega, ?_⟩
        intro g hg
        simp at hg
        rcases hg with rfl | rfl <;> assumption
      · obtain ⟨l,h1,h2⟩ := ih (n-a) (by omega) (by omega)
        refine ⟨a::l, by rw [List.sum_cons,h1]; omega, ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | h
        · omega
        exact h2 g h

def cap (a i j : Nat) : Nat :=
  if j=i then 0 else if j<i then (if i-j≤5 then 3 else 2)
  else (if a+i≤j+5 then 2 else 1)

theorem physical (a i j q t : Nat) (ha : 11≤a) (hi : i<a) (hj : j<a) :
    cuts a 6 (q*a+i) (t*a+j) ↔ q + cap a i j ≤ t := by
  unfold cuts
  simp only [intervals a ha]
  have bounds : t*a+j = q*a+i ∨ (q*a+i+a ≤ t*a+j ∧ t*a+j+6 ≤ q*a+i+2*a)
        ∨ q*a+i+2*a ≤ t*a+j ↔ q+cap a i j ≤ t := by
    by_cases b : t < q
    · have p := Nat.mul_le_mul_right a (show t+1≤q by omega)
      rw [Nat.add_mul, Nat.one_mul] at p
      omega
    by_cases u : t ≥ q+3
    · have p := Nat.mul_le_mul_right a u
      rw [Nat.add_mul] at p
      have : cap a i j ≤ 3 := by unfold cap; (repeat' split) <;> omega
      omega
    have h : t=q ∨ t=q+1 ∨ t=q+2 := by omega
    rcases h with h | h | h <;> rw [h] <;> (try simp only [Nat.add_mul, Nat.one_mul]) <;>
      unfold cap <;> (repeat' split) <;> omega
  constructor
  · rintro ⟨d,eq,hd⟩
    apply bounds.mp
    omega
  · intro ht
    have := bounds.mpr ht
    exact ⟨t*a+j-(q*a+i), by omega, by omega⟩

def opening (a : Nat) : Nat := 11*a-8

inductive Reach (a : Nat) : (Nat → Prop) → Prop where
  | base : Reach a (move a 6 (opening a) (initial a 6))
  | step {s : Nat → Prop} {x : Nat} : Reach a s → s x → Reach a (move a 6 x s)

/-- This premise is for the separately checked finite-state classifier. -/
def Certified (a : Nat) : Prop :=
  ∃ L : (Nat → Prop) → Prop, L (move a 6 (opening a) (initial a 6)) ∧
    ∀ s, Reach a s → (L s ↔ ∀ x, s x → ¬L (move a 6 x s))

theorem small (a : Nat) (ha : 11≤a) {s : Nat → Prop} (h : Reach a s) :
    ∀ x, s x → x < 13*a := by
  induction h with
  | base =>
    intro x hx
    apply Classical.byContradiction; intro h
    apply hx.2
    unfold opening
    exact ⟨x-(11*a-8),by omega,(intervals _ ha _).mpr (by omega)⟩
  | step _ _ ih => exact fun x hx => ih x hx.1

open Classical in
noncomputable def count (s : Nat → Prop) : Nat → Nat
 | 0 => 0
 | n+1 => count s n + if s n then 1 else 0

theorem drop (s : Nat → Prop) (a x : Nat) (hx : s x) (n : Nat) :
    count (move a 6 x s) n ≤ count s n ∧
    (x < n → count (move a 6 x s) n < count s n) := by
  have self : cuts a 6 x x := ⟨0,by omega,[],by simp⟩
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,count]
    by_cases h : move a 6 x s n
    · have : x ≠ n := fun e => h.2 (e ▸ self : cuts a 6 x n)
      rw [ite_eq_left h, ite_eq_left h.1]
      omega
    · rw [ite_eq_right h]
      split
      · omega
      · have : x ≠ n := by intro e; subst n; contradiction
        omega

theorem certified_wins (a : Nat) (ha : 11≤a) (cert : Certified a) :
    wins a 6 (opening a) := by
  obtain ⟨L,h0,hL⟩ := cert
  have sound : ∀ n s, Reach a s → L s → count s (13*a) ≤ n → losing a 6 n s := by
    intro n
    induction n with
    | zero =>
      intro s hr _ ht
      rw [losing]
      intro x hx
      have := (drop s a x hx (13*a)).2 (small a ha hr x hx)
      omega
    | succ n ih =>
      intro s hr hp ht
      rw [losing]
      intro x hx
      have hr' := Reach.step hr hx
      have hc := (hL s hr).mp hp x hx
      rw [hL _ hr'] at hc
      obtain ⟨y,hy⟩ := Classical.not_forall.mp hc
      have ym : move a 6 x s y := Classical.byContradiction (fun hn => hy (fun h => False.elim (hn h)))
      have yl : L (move a 6 y (move a 6 x s)) := Classical.byContradiction (fun hn => hy (fun _ => hn))
      have d1 := (drop s a x hx (13*a)).2 (small a ha hr x hx)
      have d2 := (drop _ a y ym (13*a)).1
      exact ⟨y,ym,ih _ (Reach.step hr' ym) yl (by omega)⟩
  refine ⟨⟨?_,(intervals a ha _).mpr ?_⟩,_,sound _ _ .base h0 (Nat.le_refl _)⟩ <;>
    unfold opening <;> omega

theorem refute (cert : ∀ a, 39 ≤ a → a%2=1 → Certified a) : ¬conjecture := by
  intro h
  obtain ⟨N,hN⟩ := h 6 (by decide)
  have win := certified_wins (2*N+39) (by omega) (cert _ (by omega) (by omega))
  have bad := ((hN (2*N+39) (by omega)).mp ⟨_,win⟩).2
  contradiction

#print axioms intervals
#print axioms physical
#print axioms certified_wins
#print axioms refute
end Six
