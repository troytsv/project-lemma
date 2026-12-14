module

public import Chomp026.SpecSix
public import Chomp026.Finish

@[expose] public section

namespace JournalSix

variable {a c : Nat}

theorem generation (h : c < a) (n : Nat) : S a c n ↔ Six.generated a c n := by
  constructor
  · intro hn
    induction hn with
    | empty => exact ⟨[], rfl, by simp⟩
    | @append k g _ lo hi ih =>
      obtain ⟨l, hl, hg⟩ := ih
      refine ⟨g :: l, by rw [List.sum_cons, hl, Nat.add_comm], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · omega
      exact hg x hm
  · rintro ⟨l, rfl, hgen⟩
    induction l with
    | nil => exact .empty
    | cons g l ih =>
      have hg := hgen g (by simp)
      rw [List.sum_cons, Nat.add_comm]
      exact .append (ih (fun x hx => hgen x (by simp [hx]))) hg.1 (by omega)

def positive (P : Nat → Prop) : Nat → Prop := fun x => x ≠ 0 ∧ P x

theorem initial (h : c < a) : positive (S a c) = Six.initial a c := by
  funext x
  exact propext (and_congr_right (fun _ => generation h x))

theorem deletion (h : c < a) (P : Nat → Prop) (x : Nat) :
    positive (remaining a c P x) = Six.move a c x (positive P) := by
  funext y
  apply propext
  simp only [positive, remaining, Six.move, Six.cuts, generation h, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    not_congr (exists_congr fun _ => and_comm)

theorem poison {P : Nat → Prop} (hp : P 0) {x : Nat} (hx : x ≠ 0) :
    remaining a c P x 0 := by
  refine ⟨hp, ?_⟩
  rintro ⟨d, _, eq⟩
  omega

theorem tree (h : c < a) (n : Nat) (P : Nat → Prop) (hp : P 0)
    (loss : Six.losing a c n (positive P)) : Wins a c .B P := by
  induction n generalizing P with
  | zero =>
    rw [Six.losing] at loss
    exact .answer hp fun x hx nx => (loss x ⟨nx, hx⟩).elim
  | succ n ih =>
    rw [Six.losing] at loss
    refine .answer hp ?_
    intro x hx nx
    obtain ⟨y, hy, next⟩ := loss x ⟨nx, hx⟩
    rw [← deletion h] at hy next
    rw [← deletion h] at next
    exact .choose y hy.2 hy.1 (ih _ (poison (poison hp nx) hy.1) next)

theorem restore (h : c < a) (x : Nat) (win : Six.wins a c x) :
    opening a c x := by
  obtain ⟨hx, n, loss⟩ := win
  rw [← initial h] at hx loss
  rw [← deletion h] at loss
  exact ⟨hx.2, hx.1, tree h n _ (poison S.empty hx.1) loss⟩

theorem strategy (a : Nat) (ha : 39 ≤ a) (odd : a % 2 = 1) :
    opening a 6 (11 * a - 8) :=
  restore (by omega) _ (Six.offset_six a ha odd)

theorem verified : claim := by
  refine ⟨strategy, ?_⟩
  intro conj
  obtain ⟨N, hN⟩ := conj 6 (by decide)
  let a := 2 * N + 39
  obtain ⟨legal, nz, subtree⟩ := strategy a (by unfold a; omega) (by unfold a; omega)
  have bad := ((hN a (by unfold a; omega)).mp (.choose _ legal nz subtree)).2
  contradiction

#print axioms strategy
#print axioms verified

/- Converse check. A uniform bound on the height of a strategy tree does
not follow from inductivity alone. After any opening it follows from a
finite bound on the surviving board, proved here for every c < a. -/

private theorem copies {g n : Nat} (gen : S a c n) (lo : a ≤ g)
    (hi : g + c ≤ 2 * a) (t : Nat) : S a c (n + t * g) := by
  induction t with
  | zero => simpa using gen
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact .append ih lo hi

theorem cofinite (h : c < a) {n : Nat} (hn : a * a ≤ n) : S a c n := by
  have ha : 0 < a := by omega
  have hr := Nat.mod_lt n ha
  have hq := (Nat.le_div_iff_mul_le ha).mpr hn
  have id : n = 0 + (n / a - n % a) * a + n % a * (a + 1) := by
    rw [Nat.zero_add, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
        Nat.sub_add_cancel (show n % a ≤ n / a by omega), Nat.mul_comm, Nat.add_comm]
    exact (Nat.mod_add_div n a).symm
  rw [id]
  exact copies (copies .empty (Nat.le_refl a) (by omega) _) (by omega) (by omega) _

private theorem shrink (P : Nat → Prop) (x : Nat)
    (hx : positive P x) (b : Nat) :
    Six.count (positive (remaining a c P x)) b ≤ Six.count (positive P) b ∧
    (x < b → Six.count (positive (remaining a c P x)) b < Six.count (positive P) b) := by
  have absent : ¬positive (remaining a c P x) x :=
    fun hy => hy.2.2 ⟨0, .empty, rfl⟩
  induction b with
  | zero => simp [Six.count]
  | succ b ih =>
    rw [Six.count, Six.count]
    by_cases hy : positive (remaining a c P x) b
    · have old : positive P b := ⟨hy.1, hy.2.1⟩
      have ne : x ≠ b := by rintro rfl; contradiction
      rw [ite_eq_left hy, ite_eq_left old]
      omega
    · rw [ite_eq_right hy]
      split
      · omega
      · have ne : x ≠ b := by rintro rfl; contradiction
        omega

private theorem restrictBoard {P : Nat → Prop} {b : Nat}
    (bound : ∀ x, positive P x → x < b) (x : Nat) :
    ∀ y, positive (remaining a c P x) y → y < b :=
  fun y hy => bound y ⟨hy.1, hy.2.1⟩

theorem finiteTree (h : c < a) (b n : Nat) (P : Nat → Prop)
    (bound : ∀ x, positive P x → x < b) (small : Six.count (positive P) b ≤ n)
    (win : Wins a c .B P) : Six.losing a c n (positive P) := by
  induction n generalizing P with
  | zero =>
    rw [Six.losing]
    intro x hx
    have := (shrink (a := a) (c := c) P x hx b).2 (bound x hx)
    omega
  | succ n ih =>
    rw [Six.losing]
    intro x hx
    cases win with
    | answer _ reply =>
      cases reply x hx.2 hx.1 with
      | choose y hy ny tail =>
        have py : positive (remaining a c P x) y := ⟨ny, hy⟩
        have less := (shrink (a := a) (c := c) P x hx b).2 (bound x hx)
        have le := (shrink (a := a) (c := c) _ y py b).1
        rw [← deletion h]
        refine ⟨y, py, ?_⟩
        rw [← deletion h]
        exact ih _ (restrictBoard (restrictBoard bound x) y) (by omega) tail

theorem sameOpening (h : c < a) (x : Nat) : opening a c x ↔ Six.wins a c x := by
  refine ⟨?_, restore h x⟩
  rintro ⟨hx, nx, tail⟩
  unfold Six.wins
  rw [← initial h, ← deletion h]
  refine ⟨⟨nx, hx⟩, _, finiteTree h (x + a * a) _ _ ?_ (Nat.le_refl _) tail⟩
  intro y hy
  apply Classical.byContradiction
  intro large
  exact hy.2.2 ⟨y - x, cofinite h (by omega), by omega⟩

theorem sameWinner (h : c < a) :
    Wins a c .A (S a c) ↔ ∃ x, Six.wins a c x := by
  constructor
  · intro win
    cases win with
    | choose x hx nx tail => exact ⟨x, (sameOpening h x).mp ⟨hx, nx, tail⟩⟩
  · rintro ⟨x, win⟩
    obtain ⟨hx, nx, tail⟩ := restore h x win
    exact .choose x hx nx tail

theorem sameConjecture : conjecture81 ↔ Six.conjecture := by
  constructor
  · intro journal c hc
    obtain ⟨N, hN⟩ := journal c hc
    refine ⟨N + c, fun a ha => ?_⟩
    rw [← sameWinner (show c < a by omega)]
    exact hN a (by omega)
  · intro positiveOnly c hc
    obtain ⟨N, hN⟩ := positiveOnly c hc
    refine ⟨N + c + 1, fun a ha => ?_⟩
    rw [sameWinner (show c < a by omega)]
    exact hN a (by omega)

#print axioms sameOpening
#print axioms sameWinner
#print axioms sameConjecture

end JournalSix
