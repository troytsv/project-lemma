module

public import Chomp026.Bridge

@[expose] public section

namespace Six

def Good (a k : Nat) (H : Nat → Nat) : Prop :=
  1 ≤ k ∧ k ≤ 10 ∧
  (∀ i, i < a → k ≤ H i ∧ H i ≤ k + 3) ∧
  (∀ i, i < a → (k = 1 → a ≤ i + 5 → H i ≥ 2)) ∧
  (∃ i, i < a ∧ H i = k ∧ (k = 10 → i + 8 ≤ a)) ∧
  (∀ i j, i < j → j < a →
    (j + 6 ≤ a + i → H j ≤ H i + 1) ∧
    (i + 6 ≤ j → H i ≤ H j + 2))

def clipped (a q i : Nat) (H : Nat → Nat) (j : Nat) : Nat :=
  min (H j) (q + cap a i j)

def WordRule (a : Nat) (L : Nat → (Nat → Nat) → Prop) : Prop :=
  ∀ k H, Good a k H →
    (L k H ↔ ¬∃ q i, 1 ≤ q ∧ q ≤ k + 2 ∧ i < a ∧
     (q = 1 → i + 6 ≤ a) ∧ q < H i ∧ L (min k q) (clipped a q i H))

def CongruentWord (a : Nat) (L : Nat → (Nat → Nat) → Prop) : Prop :=
  ∀ k H G, (∀ i, i < a → H i = G i) → (L k H ↔ L k G)

end Six

namespace Six

private theorem cap_le (a i j : Nat) : cap a i j ≤ 3 := by
  unfold cap
  (repeat' split) <;> omega

private theorem cap_zero (a i : Nat) : cap a i i = 0 := by
  simp [cap]

private theorem cap_pos (a i j : Nat) (h : j ≠ i) : 1 ≤ cap a i j := by
  unfold cap
  (repeat' split) <;> omega

/-- Each attack leaves a word closed under both kinds of generator addition. -/
private theorem cap_pair {a : Nat} (ha : 39 ≤ a) (p : Nat)
    (i j : Nat) (hij : i < j) :
    (j + 6 ≤ a + i → cap a p j ≤ cap a p i + 1) ∧
    (i + 6 ≤ j → cap a p i ≤ cap a p j + 2) := by
  unfold cap
  (repeat' split) <;> omega

theorem opening_good (a : Nat) (ha : 39 ≤ a) :
    Good a 10 (fun i => 10 + cap a (a-8) i) := by
  refine ⟨by decide, by decide, ?_, ?_, ⟨a-8, by omega, ?_, by omega⟩, ?_⟩
  · intro i _
    dsimp only
    have := cap_le a (a-8) i
    omega
  · intro i _ h
    contradiction
  · simp [cap_zero]
  · intro i j hij hj
    dsimp only
    have := cap_pair ha (a-8) i j hij
    omega

theorem Good.clipped {a k : Nat} (ha : 39 ≤ a) {H : Nat → Nat} (h : Good a k H)
    {q i : Nat} (hq : 1 ≤ q) (hi : i < a) (hole : q = 1 → i + 6 ≤ a)
    (play : q < H i) : Good a (min k q) (Six.clipped a q i H) := by
  rcases h with ⟨kl,ku,bounds,tail,⟨x,hx,eq,first⟩,pairs⟩
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have := bounds j hj
    have := cap_le a i j
    unfold Six.clipped
    omega
  · intro j hj hmin gap
    have := bounds j hj
    have := tail j hj
    unfold Six.clipped
    by_cases e : j = i
    · omega
    · have := cap_pos a i j e
      omega
  · by_cases hqk : k ≤ q
    · refine ⟨x,hx,?_,by omega⟩
      unfold Six.clipped
      omega
    · refine ⟨i,hi,?_,by omega⟩
      unfold Six.clipped
      rw [cap_zero]
      omega
  · intro j l hjl hl
    have := pairs j l hjl hl
    have := cap_pair ha i j l hjl
    unfold Six.clipped
    omega

/-- The real column support uses the omitted generators as holes. -/
def Represents (a : Nat) (s : Nat → Prop) (H : Nat → Nat) : Prop :=
  ∀ q i, i < a →
    (s (q*a+i) ↔ 1 ≤ q ∧ (q = 1 → i + 6 ≤ a) ∧ q < H i)

theorem row_iff (a q i : Nat) (ha : 39 ≤ a) (hi : i < a) :
    initial a 6 (q*a+i) ↔ 1 ≤ q ∧ (q = 1 → i + 6 ≤ a) := by
  unfold initial
  rw [intervals a (by omega)]
  rcases Nat.eq_zero_or_pos q with rfl | h
  · rw [Nat.zero_mul]
    omega
  by_cases he : q = 1
  · rw [he, Nat.one_mul]
    omega
  have := Nat.mul_le_mul_right a (show 2 ≤ q by omega)
  omega

theorem opening_represents (a : Nat) (ha : 39 ≤ a) :
    Represents a (move a 6 (opening a) (initial a 6))
      (fun i => 10 + cap a (a-8) i) := by
  intro q i hi
  have e : opening a = 10*a+(a-8) := by unfold opening; omega
  unfold move
  dsimp only
  rw [e, row_iff a q i ha hi, physical a (a-8) i 10 q (by omega) (by omega) hi]
  omega

theorem Represents.step {a : Nat} (ha : 39 ≤ a) {s : Nat → Prop} {H : Nat → Nat}
    (h : Represents a s H) (q i : Nat) (hi : i < a) :
    Represents a (move a 6 (q*a+i) s) (clipped a q i H) := by
  intro t j hj
  unfold move clipped
  rw [h t j hj, physical a i j q t (by omega) hi hj]
  omega

end Six

namespace Six

private theorem split_column {a : Nat} (ha : 39 ≤ a) (x : Nat) :
    ∃ q i, i < a ∧ x = q * a + i := by
  refine ⟨x/a,x%a,Nat.mod_lt x (by omega),?_⟩
  rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem Reach.word {a : Nat} (ha : 39 ≤ a) {s : Nat → Prop} (r : Reach a s) :
    ∃ k H, Good a k H ∧ Represents a s H := by
  induction r with
  | base => exact ⟨10,_,opening_good a ha,opening_represents a ha⟩
  | @step s x _ hx ih =>
    obtain ⟨k,H,ok,rep⟩ := ih
    obtain ⟨q,i,hi,rfl⟩ := split_column ha x
    obtain ⟨hq,hole,hlt⟩ := (rep q i hi).mp hx
    exact ⟨min k q,_,ok.clipped ha hq hi hole hlt,rep.step ha q i hi⟩

/-- A height is itself the row of a playable point, including at the gap columns. -/
private theorem Good.first_missing {a k : Nat} {H : Nat → Nat} (h : Good a k H)
    {i : Nat} (hi : i < a) : 1 ≤ H i ∧ (H i = 1 → i + 6 ≤ a) := by
  have := h.1
  have := h.2.2.1 i hi
  have := h.2.2.2.1 i hi
  omega

private theorem height_le {a k : Nat} {s : Nat → Prop} {H G : Nat → Nat}
    (ok : Good a k H) (rep : Represents a s H) (rep' : Represents a s G)
    (i : Nat) (hi : i < a) : G i ≤ H i := by
  apply Nat.le_of_not_gt
  intro less
  have h := ok.first_missing hi
  have p := (rep' (H i) i hi).mpr ⟨h.1,h.2,less⟩
  exact (Nat.lt_irrefl _) ((rep (H i) i hi).mp p).2.2

theorem word_unique {a k l : Nat} {s : Nat → Prop} {H G : Nat → Nat}
    (ok : Good a k H) (rep : Represents a s H) (ok' : Good a l G) (rep' : Represents a s G) :
    k = l ∧ ∀ i, i < a → H i = G i := by
  constructor
  · obtain ⟨i,hi,e,_⟩ := ok.2.2.2.2.1
    obtain ⟨j,hj,f,_⟩ := ok'.2.2.2.2.1
    have := height_le ok rep rep' i hi
    have := height_le ok' rep' rep j hj
    have := ok'.2.2.1 i hi
    have := ok.2.2.1 j hj
    omega
  · exact fun i hi =>
      Nat.le_antisymm (height_le ok' rep' rep i hi) (height_le ok rep rep' i hi)

/-- The classifier only sees the first a heights. -/
private def lifted (a : Nat) (L : Nat → (Nat → Nat) → Prop) (s : Nat → Prop) : Prop :=
  ∃ k H, Good a k H ∧ Represents a s H ∧ L k H

private theorem lifted_iff {a k : Nat} {s : Nat → Prop} {H : Nat → Nat}
    {L : Nat → (Nat → Nat) → Prop} (cong : CongruentWord a L)
    (ok : Good a k H) (rep : Represents a s H) :
    lifted a L s ↔ L k H := by
  constructor
  · rintro ⟨l,G,ok',rep',h⟩
    obtain ⟨e,eq⟩ := word_unique ok rep ok' rep'
    subst l
    exact (cong k H G eq).mpr h
  · exact fun h => ⟨k,H,ok,rep,h⟩

theorem words_certified (a : Nat) (ha : 39 ≤ a) (L : Nat → (Nat → Nat) → Prop)
    (cong : CongruentWord a L) (start : L 10 (fun i => 10 + cap a (a-8) i))
    (rule : WordRule a L) : Certified a := by
  refine ⟨lifted a L,⟨10,_,opening_good a ha,opening_represents a ha,start⟩,?_⟩
  intro s reach
  obtain ⟨k,H,ok,rep⟩ := reach.word ha
  rw [lifted_iff cong ok rep, rule k H ok]
  constructor
  · intro neg x hx win
    obtain ⟨q,i,hi,rfl⟩ := split_column ha x
    obtain ⟨hq,hole,hlt⟩ := (rep q i hi).mp hx
    have := ok.2.2.1 i hi
    exact neg ⟨q,i,hq,by omega,hi,hole,hlt,
      (lifted_iff cong (ok.clipped ha hq hi hole hlt) (rep.step ha q i hi)).mp win⟩
  · rintro deny ⟨q,i,hq,_,hi,hole,hlt,win⟩
    exact deny _ ((rep q i hi).mpr ⟨hq,hole,hlt⟩)
      ⟨min k q,_,ok.clipped ha hq hi hole hlt,rep.step ha q i hi,win⟩

#print axioms opening_good
#print axioms Good.clipped
#print axioms row_iff
#print axioms opening_represents
#print axioms Represents.step
#print axioms Reach.word
#print axioms word_unique
#print axioms words_certified

end Six
