import WatsonStars

/- Which words are ever chosen when the parity is fixed to odd?
   The upper endpoint has bit one in each of the four positions. -/
namespace WatsonOdd
open WatsonStars
set_option autoImplicit false

def omitted : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,0,0,0), (0,0,3,3), (0,3,0,3), (0,3,3,0),
   (3,0,0,3), (3,0,3,0), (3,3,0,0), (3,3,3,3)]

def odd (u w : Word) : Prop :=
  (((w 0 == u 0) ^^ (w 1 == u 1)) ^^ ((w 2 == u 2) ^^ (w 3 == u 3))) = true

def active (w : Word) : Prop :=
  ∃ l u : Word, (∀ i, l i < u i) ∧ Inside l u w ∧ odd u w

-- Neither 0 as the upper endpoint nor 3 as the lower is available.
private abbrev can (x : Fin 4) (b : Bool) : Prop := x ≠ (if b then 0 else 3)

private theorem endpoint : ∀ (x : Fin 4) (b : Bool), can x b ↔
    ∃ l u : Fin 4, l < u ∧ (x = l ∨ x = u) ∧ (x == u) = b := by
  decide +kernel

private abbrev choices (a b c d : Fin 4) : Prop :=
  ∃ i j k l : Bool, can a i ∧ can b j ∧ can c k ∧ can d l ∧ ((i ^^ j) ^^ (k ^^ l)) = true

-- Decide each two-coordinate question before comparing across words.
private def offers (a b : Fin 4) (p : Bool) : Bool :=
  decide (∃ i j : Bool, can a i ∧ can b j ∧ (i ^^ j) = p)

private theorem offers_iff (a b : Fin 4) (p : Bool) :
    offers a b p = true ↔ ∃ i j : Bool, can a i ∧ can b j ∧ (i ^^ j) = p := by
  unfold offers
  exact decide_eq_true_iff

private def feasible (a b c d : Fin 4) : Bool :=
  decide (∃ p q : Bool, offers a b p = true ∧ offers c d q = true ∧ (p ^^ q) = true)

private theorem feasible_iff (a b c d : Fin 4) :
    feasible a b c d = true ↔ choices a b c d := by
  unfold feasible
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    obtain ⟨i, j, hi, hj, e⟩ := (offers_iff a b p).mp hp
    obtain ⟨k, l, hk, hl, f⟩ := (offers_iff c d q).mp hq
    refine ⟨i, j, k, l, hi, hj, hk, hl, ?_⟩
    rw [e, f]
    exact h
  · rintro ⟨i, j, k, l, hi, hj, hk, hl, h⟩
    exact ⟨i ^^ j, k ^^ l, (offers_iff _ _ _).mpr ⟨i, j, hi, hj, rfl⟩,
      (offers_iff _ _ _).mpr ⟨k, l, hk, hl, rfl⟩, h⟩

private def listed (a b c d : Fin 4) : Bool :=
  decide ((a,b,c,d) ∈ omitted)

-- Flipping one endpoint changes membership, even with the same first three letters.
example : (0,3,0,3) ∈ omitted ∧ (0,3,0,0) ∉ omitted := by decide +kernel

private theorem table : ∀ a b c d : Fin 4, (a,b,c,d) ∈ omitted ↔ ¬ choices a b c d := by
  have check : ∀ a b c d : Fin 4, listed a b c d = true ↔ ¬ (feasible a b c d = true) := by
    decide +kernel
  intro a b c d
  have h := check a b c d
  unfold listed at h
  rw [decide_eq_true_iff, feasible_iff] at h
  exact h

private def bits (a b c d : Bool) (i : Fin 4) : Bool :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d

private theorem bridge (w : Word) : active w ↔ choices (w 0) (w 1) (w 2) (w 3) := by
  constructor
  · rintro ⟨l, u, lt, inside, h⟩
    have atPos (i : Fin 4) : can (w i) (w i == u i) :=
      (endpoint _ _).mpr ⟨l i, u i, lt i, inside i, rfl⟩
    exact ⟨w 0 == u 0, w 1 == u 1, w 2 == u 2, w 3 == u 3,
      atPos 0, atPos 1, atPos 2, atPos 3, h⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, h⟩
    have good (i : Fin 4) : can (w i) (bits a b c d i) := by
      have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases4 with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    have pairs (i : Fin 4) := (endpoint _ _).mp (good i)
    let l (i : Fin 4) := Classical.choose (pairs i)
    let u (i : Fin 4) := Classical.choose (Classical.choose_spec (pairs i))
    have spec (i : Fin 4) : l i < u i ∧ (w i = l i ∨ w i = u i) ∧
        (w i == u i) = bits a b c d i :=
      Classical.choose_spec (Classical.choose_spec (pairs i))
    refine ⟨l, u, fun i => (spec i).1, fun i => (spec i).2.1, ?_⟩
    unfold odd
    rw [(spec 0).2.2, (spec 1).2.2, (spec 2).2.2, (spec 3).2.2]
    exact h

theorem eight : omitted.Nodup ∧ omitted.length = 8 ∧
    ∀ w : Word, (w 0, w 1, w 2, w 3) ∈ omitted ↔ ¬active w := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro w
  rw [bridge]
  exact table _ _ _ _

end WatsonOdd
