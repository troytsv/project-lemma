module

public import Lemma040.GLCounts
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

theorem strip {i : Nat} {R : Mask} (hi : i ∈ hubs) (hr : R ∈ side i) :
    R ⊆ cells ∧ insert i R ∈ spokes ∧ R.card = 3 :=
  (show ∀ j ∈ hubs, ∀ L ∈ side j, L ⊆ cells ∧ insert j L ∈ spokes ∧ L.card = 3
   by decide) i hi R hr

theorem strip_inter (X : Mask) {R : Mask} (sub : R ⊆ cells) :
    cell X ∩ R = X ∩ R := by
  rw [cell,inter_assoc,inter_eq_right.mpr sub]

theorem Tight.transversal (d : Tight k v A w) (X : Mask) (x : X ∈ rest A)
    (i : Nat) (hi : i ∈ hubs) (abs : i ∉ X) : ∀ R ∈ side i, (cell X ∩ R).card = 1 := by
  have hab : ∀ R ∈ side i, (cell X ∩ R).Nonempty := by
    intro R hr
    obtain ⟨sub,mem,_⟩ := strip hi hr
    rw [strip_inter X sub]
    exact meet_strip d.wt d.grid (rest_sub A x) i R abs (mem_erase.mp mem).2
  exact (show ∀ j ∈ hubs, ∀ B ∈ powersetCard 3 cells, (∀ L ∈ side j, (B ∩ L).Nonempty) →
    ∀ L ∈ side j, (B ∩ L).card = 1 by decide +kernel) i hi (cell X)
      (mem_powersetCard.mpr ⟨inter_subset_right,(d.trip x).2.1⟩) hab

theorem Tight.proper (d : Tight k v A w) (X : Mask) (x : X ∈ rest A)
    (i : Nat) (hi : i ∈ hubs) (pres : i ∈ X) : cell X ∉ side i := by
  intro r
  have sp := (strip hi r).2.1
  have eq := d.minimal sp (rest_sub A x) (insert_subset pres inter_subset_left)
  exact (mem_sdiff.mp (mem_erase.mp x).2).2 (eq.symm ▸ (mem_erase.mp sp).2)

theorem Tight.balanced (d : Tight k v A w) (i : Nat) (hi : i ∈ hubs) (R : Mask)
    (hr : R ∈ side i) :
    (∑ X ∈ tower (rest A) i, (cell X ∩ R).card * w X) = Weighted.load (rest A) w i := by
  obtain ⟨sub,_,three⟩ := strip hi hr
  have cnt : (∑ X ∈ rest A, (cell X ∩ R).card * w X) = (∑ X ∈ rest A, w X) := by
    simp only [strip_inter _ sub]
    rw [← region,d.rest_mass,← three,← constant_sum]
    exact sum_congr rfl fun j hj => d.cell_eq j (sub hj)
  have eq : (∑ X ∈ rest A, ((cell X ∩ R).card * w X + (if i ∈ X then w X else 0))) =
            (∑ X ∈ rest A, (w X + (if i ∈ X then (cell X ∩ R).card * w X else 0))) := by
    refine sum_congr rfl fun X x => ?_
    by_cases p : i ∈ X
    · rw [ite_eq_left p,ite_eq_left p,add_comm]
    rw [ite_eq_right p,ite_eq_right p,d.transversal X x i hi p R hr,Nat.one_mul]
  rw [sum_add_distrib,sum_add_distrib,cnt] at eq
  rw [tower,Weighted.load,sum_filter,sum_filter]
  exact (Nat.add_left_cancel eq).symm

theorem same_single {P Q : Mask} (hp : P.card = 1) (hq : Q.card = 1) {i : Nat}
    (ip : i ∈ P) (iq : i ∈ Q) : P = Q := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp hp
  obtain ⟨b,rfl⟩ := card_eq_one.mp hq
  rw [← mem_singleton.mp ip, ← mem_singleton.mp iq]

theorem Tight.agree (d : Tight k v A w) (X : Mask) (x : X ∈ rest A)
    (Y : Mask) (y : Y ∈ rest A) (sep : Disjoint (cell X) (cell Y)) :
    core X = core Y ∨ tag X = tag Y := by
  obtain ⟨i,hit⟩ := d.wt.meet X (rest_sub A x) Y (rest_sub A y)
  obtain ⟨xi,yi⟩ := mem_inter.mp hit
  have p : i ∈ center ∪ cells ∪ tags := by
    rw [show center ∪ cells ∪ tags = range 16 by decide]
    exact d.wt.sub X (rest_sub A x) xi
  rcases mem_union.mp p with b | b
  · rcases mem_union.mp b with c | c
    · exact Or.inl (same_single (d.trip x).1 (d.trip y).1
        (mem_inter.mpr ⟨xi,c⟩) (mem_inter.mpr ⟨yi,c⟩))
    exact (disjoint_left.mp sep (mem_inter.mpr ⟨xi,c⟩) (mem_inter.mpr ⟨yi,c⟩)).elim
  exact Or.inr (same_single (d.trip x).2.2 (d.trip y).2.2
    (mem_inter.mpr ⟨xi,b⟩) (mem_inter.mpr ⟨yi,b⟩))

end Capacity16.Grid
