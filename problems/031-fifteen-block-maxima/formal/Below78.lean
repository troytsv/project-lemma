import Endpoint78
import Shape78

open Finset
namespace Stars15.Small

open Envelope Envelope.Original

/-- Perturb the example on 77 points by one six-set. The ratio tends
    to 77/23, but no ninth four-set is compatible. -/
theorem below77 (t : ℕ) (ht : 61 ≤ t) :
    ∃ (s : Family) (n : Edge → ℕ), (∀ p ∈ s, 0 < n p) ∧
      (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) ∧
      (∑ p ∈ s, n p) = 77*t+1 ∧ (∀ i, (∑ p ∈ star s i, n p) ≤ 23*t+1) ∧
      (fours s).card = 8 ∧ ∀ p : Edge, p.card = 4 → (∀ q ∈ s, (p ∩ q).Nonempty) → p ∈ s := by
  obtain ⟨s,n,U,_,pos,hi,total,cap,num,six,absent,hit,miss⟩ := example77
  let u := insert U s
  let m (p : Edge) := if p = U then 1 else n p * t
  have same (p : Edge) (ps : p ∈ s) : m p = n p * t :=
    ite_eq_right (fun e : p = U => absent (e ▸ ps))
  have special : m U = 1 := ite_eq_left rfl
  have positive (p : Edge) (hp : p ∈ u) : 0 < m p := by
    rcases mem_insert.mp hp with e|ps
    · rw [e,special];decide
    rw [same p ps]
    exact Nat.mul_pos (pos p ps) (by omega)
  have contact (p : Edge) (hp : p ∈ u) (q : Edge) (hq : q ∈ u) : (p ∩ q).Nonempty := by
    rcases mem_insert.mp hp with e|ps
    · rw [e]
      rcases mem_insert.mp hq with f|qs
      · rw [f,inter_self];exact card_pos.mp (by omega)
      exact hit q qs
    rcases mem_insert.mp hq with f|qs
    · rw [f,inter_comm];exact hit p ps
    exact hi p ps q qs
  have mass : ∑ p ∈ u, m p = 77*t+1 := by
    unfold u
    rw [sum_insert absent,special,sum_congr rfl same,←sum_mul,total,add_comm]
  have size (i : Site) : (∑ p ∈ star u i, m p) ≤ 23*t+1 := by
    have a : (∑ p ∈ star s i, m p) = 23*t := by
      rw [sum_congr (s₁ := star s i) rfl (fun p hp => same p (mem_filter.mp hp).1),← sum_mul,cap i]
    unfold star at a ⊢
    unfold u
    rw [sum_filter,sum_insert absent,special,←sum_filter,a]
    split <;> omega
  have keep : fours u = fours s := by
    ext p
    simp only [fours,u,mem_filter,mem_insert]
    by_cases e : p = U
    · subst p; simp [six]
    simp [e]
  have card : (fours u).card = 8 := keep ▸ num
  refine ⟨u,m,positive,contact,mass,size,card,?_⟩
  have hi' : 87*((23*t+1:ℕ):ℝ) ≤ 26 * (∑ q ∈ u, (m q:ℝ)) := by
    rw [← Nat.cast_sum,mass]
    exact_mod_cast (show 87*(23*t+1) ≤ 26*(77*t+1) by omega)
  have c (x : Site) : load u (fun q => (m q:ℝ)) x ≤ ((23*t+1:ℕ):ℝ) := by
    rw [load,← Nat.cast_sum]
    exact_mod_cast size x
  obtain ⟨F,G,f,_,fc,add,_,four,_,_,_,recover⟩ :=
    shape u _ _ (by positivity) (fun _ _ => Nat.cast_nonneg _)
      (fun p hp _ q hq _ => contact p hp q hq) c hi'
  have fg : F ⊆ G := by rw [add];exact subset_insert _ _
  have sub : F ⊆ fours u := fun p hp => mem_filter.mpr ⟨f hp,four p (fg hp)⟩
  have eq := (eq_of_subset_of_card_le sub (by omega)).trans keep
  intro p pc meets
  have pg := recover p pc (fun q hq _ => meets q hq)
  rw [add] at pg
  rcases mem_insert.mp pg with missing | pf
  · obtain ⟨i,hi'⟩ := meets U (mem_insert_self U s)
    obtain ⟨ip,iu⟩ := mem_inter.mp hi'
    rw [missing,eq] at ip
    exact False.elim (miss _ iu (mem_filter.mp ip).2)
  exact f pf

end Stars15.Small
