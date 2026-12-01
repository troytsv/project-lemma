import DeckCollision
import ErrorUnits

namespace Design13.Cyclic
open TripleDeck

theorem total_scale (rs : List Nat) (k : Nat) (w : Nat → Nat) :
    total rs (fun r => k * w r) = k * total rs w := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih => rw [total_cons, total_cons, ih, Nat.mul_add]

theorem balance_mod (ss : List Nat) (h : ∀ b ∈ ss, b ∈ representatives 6)
    (t : Nat) (ht : t ∈ triples) :
    let c := count (developed ss)
    total (units rows (up c)) (fun r => cell r t) % 3 =
    total (units rows (down c)) (fun r => cell r t) % 3 := by
  let c := count (developed ss)
  have hc : total rows (fun r => c r * cell r t) = 3 * c t :=
    (total_congr (fun r _ => Nat.mul_comm (c r) (cell r t))).trans (developed_triple ss h ht)
  have hb := unit_balance rows c (fun r => cell r t)
  rw [total_scale, hc] at hb
  change total (units rows (up c)) _ % 3 = total (units rows (down c)) _ % 3
  omega

theorem one_member {xs : List Nat} (h : xs.length = 1) : ∃ a, xs = [a] := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => exact ⟨a,rfl⟩
    | cons b xs => simp at h

theorem two_members {xs : List Nat} (h : xs.length = 2) : ∃ a b, xs = [a,b] := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    have hx : xs.length = 1 := by simpa using h
    obtain ⟨b,rfl⟩ := one_member hx
    exact ⟨a,b,rfl⟩

theorem short_zero (p n : List Nat) (hlen : p.length = n.length) (hs : p.length ≤ 2)
    (hp : ∀ r ∈ p, r ∈ rows) (hn : ∀ r ∈ n, r ∈ rows)
    (hd : ∀ r ∈ p, r ∉ n)
    (he : ∀ t ∈ triples, total p (fun r => cell r t) % 3 = total n (fun r => cell r t) % 3) :
    p.length + n.length = 0 := by
  by_cases h0 : p.length = 0
  · omega
  by_cases h1 : p.length = 1
  · obtain ⟨a, rfl⟩ := one_member h1
    obtain ⟨b, rfl⟩ := one_member (hlen.symm.trans h1)
    have ha := hp a (by simp)
    have hb := hn b (by simp)
    have hm := overlap ha ha hb hb (fun t ht => by
      have hz := he t ht
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hz
      omega)
    have bad := hd a (by simp)
    rcases hm with heq|heq <;> simp [heq] at bad
  · have h2 : p.length = 2 := by omega
    obtain ⟨a,b,rfl⟩ := two_members h2
    obtain ⟨c,d,rfl⟩ := two_members (hlen.symm.trans h2)
    have hm := overlap (hp a (by simp)) (hp b (by simp)) (hn c (by simp)) (hn d (by simp))
      (fun t ht => by simpa [total] using he t ht)
    have bad := hd a (by simp)
    rcases hm with heq|heq <;> simp [heq] at bad

/-- All cyclic 22-orbit families use six-point starter masks and ordinary
    pointwise containment in the physically developed family. -/
theorem cyclic_gap (ss : List Nat) (h : ∀ b ∈ ss, b ∈ representatives 6)
    (size : ss.length = 22) :
    error rows (count (developed ss)) = 0 ∨ 6 ≤ error rows (count (developed ss)) := by
  let c := count (developed ss)
  by_cases good : 6 ≤ error rows c
  · exact Or.inr good
  apply Or.inl
  have totalC : total rows c = 6 * rows.length := by
    rw [row_count, developed_sum ss h, size]
  have hl := unit_lengths rows c totalC
  have bound := small_units rows c
  have hz := short_zero (units rows (up c)) (units rows (down c)) hl (by omega)
    (fun _ hr => (unit_member hr).1) (fun _ hr => (unit_member hr).1)
    (units_disjoint rows c) (balance_mod ss h)
  exact no_units rows c hz

#print axioms cyclic_gap
end Design13.Cyclic
