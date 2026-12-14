module

public import Deletion019.Worst133
public import Deletion019.Score27
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Score27Pilot
open Finset Packed019 Modular019
variable (K : Type*) [CommRing K] [DecidableEq K]

def points (xs : List ℕ) : Finset K := xs.toFinset.image fun z : ℕ => (z : K)

def effective (p : ℕ) := if p ≤ 141 then p else 0

theorem effective_mem (p : ℕ) (hp : p=0 ∨ p.Prime ∧ 29 ≤ p) : effective p ∈ moduli := by
  rcases hp with rfl | ⟨hp, hlo⟩
  · decide
  unfold effective
  split
  · rename_i h
    have pin : p ∈ ((List.range' 29 113).filter fun a => decide a.Prime) := by
      exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-29,by omega, by omega⟩,decide_eq_true hp⟩
    have hsub : ((List.range' 29 113).filter fun a => decide a.Prime) ⊆ moduli := by
      decide +kernel
    exact hsub pin
  · decide

theorem mem_points {xs : List ℕ} {x : K} :
    x ∈ points K xs ↔ ∃ n ∈ xs, (n : K) = x := by simp [points]

theorem values_effective (p : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 47) :
    values (effective p) xs = values p xs := by
  unfold effective
  split
  · rfl
  · rename_i hp
    unfold values
    apply List.flatMap_congr
    intro x hx
    apply List.map_congr_left
    intro y _
    have := h x hx
    rw [Nat.mod_zero, Nat.mod_eq_of_lt (show 2*x+47-y < p by omega)]

theorem count_eq (p : ℕ) [CharP K p] (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 47) :
    count (effective p) xs = (reflections (points K xs)).card % 63 := by
  let f : ℕ → K := fun z => (z : K) - 47
  have ev (x y : ℕ) (hy : y ∈ xs) :
      f ((2*x+47-y)%p) = 2*(x:K)-(y:K) := by
    have := h y hy
    dsimp [f]
    rw [← CharP.natCast_eq_natCast_mod K p, Nat.cast_sub (by omega)]
    push_cast
    ring
  have he : (values p xs).toFinset.image f = reflections (points K xs) := by
    ext z
    rw [mem_image,mem_reflections]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      exact ⟨_,(mem_points K).mpr ⟨x,hx,rfl⟩,_,(mem_points K).mpr ⟨y,hy,rfl⟩,(ev x y hy).symm⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (mem_points K).mp ha
      obtain ⟨y,hy,rfl⟩ := (mem_points K).mp hb
      exact ⟨_,List.mem_toFinset.mpr (List.mem_flatMap.mpr
        ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩),ev x y hy⟩
  have red (z : ℕ) (hz : z ∈ (values p xs).toFinset) : z % p = z := by
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hy
    exact Nat.mod_mod _ _
  have hinj : Set.InjOn f ((values p xs).toFinset : Set ℕ) := by
    intro x hx y hy hxy
    have hab : (x : K) = (y : K) := by
      change (x:K)-47=(y:K)-47 at hxy
      exact sub_left_inj.mp hxy
    have he' : x%p = y%p := (CharP.natCast_eq_natCast K p).mp hab
    rwa [red x hx,red y hy] at he'
  rw [count,values_effective p xs h,pack_mod,← he,card_image_of_injOn hinj]

theorem erase_points (xs : List ℕ) (hlen : xs.length = 6) (hc : (points K xs).card = 6)
    (z : ℕ) (hz : z ∈ xs) : points K (xs.erase z) = (points K xs).erase (z : K) := by
  have hu : points K xs = insert (z : K) (points K (xs.erase z)) := by
    ext w
    rw [mem_insert,mem_points,mem_points]
    constructor
    · rintro ⟨n,hn,rfl⟩
      by_cases he : n=z
      · exact Or.inl (congrArg _ he)
      · exact Or.inr ⟨n,(List.mem_erase_of_ne he).mpr hn,rfl⟩
    · rintro (rfl|⟨n,hn,rfl⟩)
      · exact ⟨z,hz,rfl⟩
      · exact ⟨n,List.mem_of_mem_erase hn,rfl⟩
  have hab : (z : K) ∉ points K (xs.erase z) := by
    intro hz'
    have hle : (points K (xs.erase z)).card ≤ (xs.erase z).length :=
      card_image_le.trans (List.toFinset_card_le _)
    rw [List.length_erase_of_mem hz] at hle
    rw [hu,insert_eq_of_mem hz'] at hc
    omega
  rw [hu,erase_insert hab]

theorem worst_excludes (p : ℕ) [CharP K p] (hp : p = 0 ∨ p.Prime ∧ 29 ≤ p)
    (xs : List ℕ) (hx : xs ∈ candidates) (hc : (points K xs).card = 6)
    (hf : ProgressionFree (points K xs)) (hs : (reflections (points K xs)).card ≤ 27) :
    ∃ z ∈ points K xs, (reflections ((points K xs).erase z)).card ≤ 21 := by
  by_contra! hn
  obtain ⟨h27,h22⟩ := Score27.physical_equality _ hc hf hs (fun z hz => hn z hz)
  have hgood := List.all_eq_true.mp finite_checks xs hx
  simp only [Bool.and_eq_true, beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at hgood
  obtain ⟨⟨hlen,hb⟩,hmods⟩ := hgood
  have hreject := hmods _ (effective_mem p hp)
  unfold rejects at hreject
  change (reflections (points K xs)).card = 27 at h27
  rw [count_eq K p xs hb,h27] at hreject
  have hex : xs.any (fun z => count (effective p) (xs.erase z) != 22) = true := hreject
  obtain ⟨z,hz,hfalse⟩ := List.any_eq_true.mp hex
  have hdel := h22 _ ((mem_points K).mpr ⟨z,hz,rfl⟩)
  change (reflections ((points K xs).erase (z : K))).card = 22 at hdel
  rw [count_eq K p (xs.erase z) (fun _ hy => hb _ (List.mem_of_mem_erase hy)),
    erase_points K xs hlen hc z hz,hdel] at hfalse
  contradiction

theorem small_prime (p : ℕ) [Fact p.Prime] (hp : p < 29) (A : Finset (ZMod p))
    (hc : A.card=6) (hf : ProgressionFree A) (hs : (reflections A).card ≤ 27) :
    ∃ z ∈ A, (reflections (A.erase z)).card ≤ 21 := by
  by_contra! hn
  obtain ⟨h27,_⟩ := Score27.physical_equality A hc hf hs hn
  change (reflections A).card = 27 at h27
  have bound := card_le_univ (reflections A)
  rw [ZMod.card,h27] at bound
  have prime : p.Prime := Fact.out
  interval_cases p <;> norm_num at prime

theorem physical_prime (p : ℕ) [Fact p.Prime] (xs : List ℕ) (hx : xs ∈ candidates)
    (hc : (points (ZMod p) xs).card = 6) (hf : ProgressionFree (points (ZMod p) xs))
    (hs : (reflections (points (ZMod p) xs)).card ≤ 27) :
    ∃ z ∈ points (ZMod p) xs, (reflections ((points (ZMod p) xs).erase z)).card ≤ 21 := by
  by_cases hp : 29 ≤ p
  · exact worst_excludes _ p (.inr ⟨Fact.out,hp⟩) _ hx hc hf hs
  · exact small_prime p (by omega) _ hc hf hs

theorem physical_integer (xs : List ℕ) (hx : xs ∈ candidates)
    (hc : (points ℤ xs).card = 6) (hf : ProgressionFree (points ℤ xs))
    (hs : (reflections (points ℤ xs)).card ≤ 27) :
    ∃ z ∈ points ℤ xs, (reflections ((points ℤ xs).erase z)).card ≤ 21 :=
  worst_excludes ℤ 0 (.inl rfl) _ hx hc hf hs

#print axioms small_prime
#print axioms physical_prime
#print axioms physical_integer
#print axioms count_eq
#print axioms worst_excludes
end Score27Pilot
