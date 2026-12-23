module

public import Lemma030.Normalize
public import Lemma030.SidonKernels

@[expose] public section

/-! A size-five subcase with all nonzero differences simple and their
support invariant under doubling. We test at most 120 unordered triples
per support, after proving the reduction on the actual set. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}

private lemma sorted_three {S : Finset (ZMod p)} (hc : S.card = 3) :
    ∃ x y z, x.val < y.val ∧ y.val < z.val ∧ S = {x,y,z} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  have h₁ := (ZMod.val_injective p).ne hxy
  have h₂ := (ZMod.val_injective p).ne hxz
  have h₃ := (ZMod.val_injective p).ne hyz
  have hcases : (x.val < y.val ∧ y.val < z.val) ∨ (x.val < z.val ∧ z.val < y.val) ∨
      (y.val < x.val ∧ x.val < z.val) ∨ (y.val < z.val ∧ z.val < x.val) ∨
      (z.val < x.val ∧ x.val < y.val) ∨ (z.val < y.val ∧ y.val < x.val) := by omega
  rcases hcases with h|h|h|h|h|h
  · exact ⟨x,y,z,h.1,h.2,rfl⟩
  · exact ⟨x,z,y,h.1,h.2,by ext t; simp only [mem_insert,mem_singleton]; grind⟩
  · exact ⟨y,x,z,h.1,h.2,by ext t; simp only [mem_insert,mem_singleton]; grind⟩
  · exact ⟨y,z,x,h.1,h.2,by ext t; simp only [mem_insert,mem_singleton]; grind⟩
  · exact ⟨z,x,y,h.1,h.2,by ext t; simp only [mem_insert,mem_singleton]; grind⟩
  · exact ⟨z,y,x,h.1,h.2,by ext t; simp only [mem_insert,mem_singleton]; grind⟩

private lemma room_contra (h : bad 5 16 B) (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    (ht : ruled (D B)) : False := by
  let S := (B.erase 0).erase 1
  have h1' : 1 ∈ B.erase 0 := mem_erase.mpr ⟨one_ne_zero,h1⟩
  have hc : S.card = 3 := by
    unfold S
    rw [card_erase_of_mem h1', card_erase_of_mem h0,h.1]
  have hs : S ⊆ room (D B) := by
    intro v hv
    obtain ⟨hv1,hv⟩ := mem_erase.mp hv
    obtain ⟨hv0,hv⟩ := mem_erase.mp hv
    refine mem_filter.mpr ⟨by simpa using diff_mem h0 hv hv0,
      diff_mem h1 hv hv1,?_,?_,?_⟩
    · intro he
      exact hv1 (h.2.1 _ hv _ h1 _ h0 (by rw [he]; ring))
    · intro he
      exact hv0 (h.2.1 _ hv _ h0 _ h1 (by rw [he]; ring))
    · intro he
      exact hv0 (h.2.1 _ h0 _ hv _ h1 (by rw [he,zero_add])).symm
  obtain ⟨x,y,z,hxy,hyz,he⟩ := sorted_three hc
  have hb : B = {0,1,x,y,z} := by
    rw [← he]
    unfold S
    rw [insert_erase h1',insert_erase h0]
  have hp := ht x (hs (by simp [he])) y (hs (by simp [he])) z (hs (by simp [he])) hxy hyz
  exact hp (hb ▸ h)

lemma orbit_sub (h : ∀ d ∈ D B, 2*d ∈ D B) {a : ZMod p} (ha : a ∈ D B) :
    orbit p a ⊆ D B := by
  have hi : ∀ i : ℕ, (2 : ZMod p)^i*a ∈ D B := by
    intro i
    induction i with
    | zero => simpa using ha
    | succ i ih => rw [pow_succ',mul_assoc]; exact h _ ih
  intro v hv
  obtain ⟨i,_,hv⟩ := mem_biUnion.mp hv
  rcases mem_insert.mp hv with rfl | hv
  · exact hi i
  rw [mem_singleton.mp hv]
  obtain ⟨hn,hp⟩ := mem_D.mp (hi i)
  exact mem_D.mpr ⟨neg_ne_zero.mpr hn,by rwa [r_neg]⟩

private lemma orders (hp : 15 ≤ p) (hd : p ∣ 2^20 - 1) : p = 31 ∨ p = 41 := by
  have h := Fact.out (p := p.Prime)
  change p ∣ 3*(5*(5*(11*(31*41)))) at hd
  have hd' : p ∣ 31*41 := by
    rcases h.dvd_mul.mp hd with ha|hb
    · have := Nat.le_of_dvd (by decide) ha; omega
    rcases h.dvd_mul.mp hb with ha|hb
    · have := Nat.le_of_dvd (by decide) ha; omega
    rcases h.dvd_mul.mp hb with ha|hb
    · have := Nat.le_of_dvd (by decide) ha; omega
    rcases h.dvd_mul.mp hb with ha|hb
    · have := Nat.le_of_dvd (by decide) ha; omega
    exact hb
  simpa only [Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 41)] using h.dvd_mul.mp hd'

theorem sidon_excluded (h : bad 5 16 B) (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    (hc : (D B).card = 20) (hs : ∀ d ∈ D B, 2*d ∈ D B) : False := by
  have hp := p_card (D B)
  have hd := stable_product (D B) 2 (by decide) (by omega) (fun d hd => (mem_D.mp hd).1)
    (by simpa using hs)
  rw [hc] at hd
  have hi := orbit_sub hs (show 1 ∈ D B by simpa using diff_mem h0 h1 one_ne_zero)
  apply room_contra h h0 h1
  rcases orders (by omega : 15 ≤ p) hd with h31|h41
  · subst p
    have hv : ¬ D B ⊆ orbit 31 1 := by
      intro he
      have := card_le_card he
      rw [hc,orbit31.1] at this
      omega
    obtain ⟨v,hv,hn⟩ := not_subset.mp hv
    obtain ⟨hn',hor⟩ := orbit31.2 v (mem_D.mp hv).1 hn
    have he := eq_of_subset_of_card_le (union_subset hi (orbit_sub hs hv)) (by omega)
    rw [← he]
    rcases hor with hh | hh
    · rw [hh]; exact ruled31a
    · rw [hh]; exact ruled31b
  · subst p
    rw [← eq_of_subset_of_card_le hi (by rw [orbit41,hc])]
    exact ruled41

end Reflection
