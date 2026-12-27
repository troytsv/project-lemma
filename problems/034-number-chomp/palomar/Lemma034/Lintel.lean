module

public import Lemma034.WarpPlant

@[expose] public section

namespace Chomp.Loom.Lintel

variable {Z : Chomp.Chain.Net} {D : Grid Z} {h : Block}

private theorem stripNotLast (h : Block) (s l : Bool) : Row.strip h s l ≠ last := by
  intro e
  change Row.strip h s l = Row.port 18 true at e
  cases e

private theorem stripValue (S : Script D) (h : Block) (s : Bool) :
    S.point h s = 51 * radix D + 1024 * S.val (pkey h.b h.d h.i s) := by
  cases h with
  | mk b d i =>
    simp only [Script.point, Script.raw, zone, ite_eq_right (stripNotLast ⟨b, d, i⟩ s false),
      pkey, bare, up, Nat.add_zero]

private theorem stripRise (S : Script D) (h : Block) (s : Bool) :
    S.raw (.strip h s true) = S.point h s + Repeat.width h.d := by
  simp only [Script.point, Script.raw, zone, ite_eq_right (stripNotLast h s true),
    ite_eq_right (stripNotLast h s false), bare, up, Nat.add_zero]

private theorem stripMem (S : Script D) (o : D.okay h) (s l : Bool) :
    S.A (24 * scale D + S.raw (.strip h s l)) ∧
      S.lowRow h.b (24 * scale D + S.raw (.strip h s l)) :=
  ⟨⟨_, ⟨.raw (.strip h s l), o, rfl⟩, rfl⟩, ⟨_, ⟨h, s, l, o, rfl, rfl⟩, rfl⟩⟩

theorem dims (S : Script D) (o : D.okay h) :
    0 < (S.quad h).w ∧ (S.quad h).a + (S.quad h).w < (S.quad h).b ∧
      (S.quad h).b + (S.quad h).w ≤ S.lastRow := by
  have useful : D.useful (pkey h.b h.d h.i true) := by
    cases h
    exact ⟨o, rfl⟩
  have lt := S.inc (S.num.pq h.b h.d h.i o.1 o.2) useful
  have width : Repeat.width h.d ≤ 18 := (rise (r₁ := .strip h true true) o).1
  have last : S.point h true + Repeat.width h.d ≤ S.edge := by
    rw [← stripRise]
    exact S.lastBound (c := .raw (.strip h true true)) o
  refine ⟨by change 0 < 10 + 2 * h.d; omega, ?_, ?_⟩
  · change 24 * scale D + S.point h false + Repeat.width h.d <
      24 * scale D + S.point h true
    rw [stripValue S h false, stripValue S h true]
    omega
  · change 24 * scale D + S.point h true + Repeat.width h.d ≤ 24 * scale D + S.edge
    omega

theorem corners (S : Script D) (o : D.okay h) :
    ∀ i, Marks4.corner (S.quad h) i → S.A i ∧ S.lowRow h.b i := by
  have raised (s : Bool) : 24 * scale D + S.point h s + Repeat.width h.d =
      24 * scale D + S.raw (.strip h s true) := by
    rw [stripRise, Nat.add_assoc]
  intro i c
  rcases c with rfl | rfl | rfl | rfl
  · exact stripMem S o false false
  · simpa only [Script.quad, raised] using stripMem S o false true
  · exact stripMem S o true false
  · simpa only [Script.quad, raised] using stripMem S o true true

theorem diagonal (S : Script D) (o : D.okay h) :
    ∀ x, S.A x → x ≠ (S.quad h).a → Band.link S.R x ((S.quad h).a + (S.quad h).k) := by
  rintro x ⟨t, ht, rfl⟩ ne
  have diff : t ≠ S.point h false := by
    intro e
    apply ne
    rw [e]
    rfl
  have le : t ≤ S.seed h := by
    have := Script.rowBound ht
    have := S.seedBound o
    omega
  have extra : S.extra (S.seed h - t) h := ⟨o, t, ht, diff, by omega⟩
  refine ⟨48 * scale D + (S.seed h - t),
    .inr (.inr (.inl ⟨_, .inr ⟨h, extra⟩, rfl⟩)), ?_⟩
  have eq := S.missingVal o
  change (24 * scale D + S.point h false) + (48 * scale D + S.missing h) =
    (24 * scale D + t) + (48 * scale D + (S.seed h - t))
  omega

theorem spaced (S : Script D) :
    ∀ b d i j, d < 5 → i < j → j < D.copies →
      (S.quad ⟨b, d, i⟩).b + (S.quad ⟨b, d, i⟩).w < (S.quad ⟨b, d, j⟩).a := by
  intro b d i j hd hij hj
  have useful : D.useful (pkey b d j false) := ⟨⟨hd, hj⟩, rfl⟩
  have lt := S.inc (S.num.order b d i j hd hij hj) useful
  have oi : D.okay ⟨b, d, i⟩ := ⟨hd, Nat.lt_trans hij hj⟩
  have width : Repeat.width d ≤ 18 := (rise (r₁ := .strip ⟨b, d, i⟩ true true) oi).1
  change 24 * scale D + S.point ⟨b, d, i⟩ true + Repeat.width d <
    24 * scale D + S.point ⟨b, d, j⟩ false
  have first : S.point ⟨b, d, i⟩ true = 51 * radix D + 1024 * S.val (pkey b d i true) :=
    stripValue S ⟨b, d, i⟩ true
  have second : S.point ⟨b, d, j⟩ false = 51 * radix D + 1024 * S.val (pkey b d j false) :=
    stripValue S ⟨b, d, j⟩ false
  rw [first, second]
  omega


end Chomp.Loom.Lintel
