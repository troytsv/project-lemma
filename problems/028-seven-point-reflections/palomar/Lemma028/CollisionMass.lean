module

public import Lemma028.Extension

@[expose] public section

namespace Reflection019.Extension
open Finset

def crossWith (p : Law) (l : List Law) : List ℤ :=
  (l.filter (fun q => p.2 ≠ q.2)).map (crossing p)

/-- Each unordered pair of intersecting functions contributes its root once. -/
def rootBag : List Law → List ℤ
  | [] => []
  | p :: ps => crossWith p ps ++ rootBag ps

theorem losses_le_pairs {z : ℚ} {t : ℤ} (hz : (t : ℚ) = 6*z) (l : List Law)
    (hd : l.Nodup) (hs : ∀ p ∈ l, -1 ≤ p.2 ∧ p.2 ≤ 2) :
    l.length ≤ (l.map (evaluate z)).toFinset.card + (rootBag l).count t := by
  induction l with
  | nil => simp [rootBag]
  | cons p ps ih =>
    obtain ⟨hpn,hpd⟩ := List.nodup_cons.mp hd
    have hps (q : Law) (hq : q ∈ ps) := hs q (List.mem_cons_of_mem _ hq)
    have hind := ih hpd hps
    simp only [List.length_cons,List.map_cons,List.toFinset_cons,rootBag,List.count_append]
    by_cases hv : evaluate z p ∈ (ps.map (evaluate z)).toFinset
    · obtain ⟨q,hq,hv'⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hne : p ≠ q := fun e => hpn (e ▸ hq)
      obtain ⟨hdiff,ht⟩ := cross_eq (hs p (by simp)) (hps q hq) hne hv'.symm
      have fixed : crossing p q = t := by exact_mod_cast ht.trans hz.symm
      have hm : t ∈ crossWith p ps := by
        simp only [crossWith,List.mem_map,List.mem_filter,decide_eq_true_eq]
        exact ⟨q,⟨hq, hdiff⟩,fixed⟩
      have := List.count_pos_iff.mpr hm
      rw [insert_eq_of_mem hv]
      omega
    · rw [Finset.card_insert_of_notMem hv]
      omega

theorem crossing_mass {b : List ℤ} (hn : (laws b).Nodup) {z : ℚ} {t : ℤ} (hz : (t : ℚ) = 6*z)
    (h : (reflections (lineSet b z)).card ≤ 26) :
    (laws b).length - 26 ≤ (rootBag (laws b)).count t := by
  have loss := losses_le_pairs hz (laws b) hn (fun _ hp => law_slope hp)
  have sub : ((laws b).map (evaluate z)).toFinset ⊆ reflections (lineSet b z) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact law_value hp z
  have le := Finset.card_le_card sub
  omega

/-- Only a value occurring at least `need` times can produce enough coincidences.
The cut positions affect runtime. At a leaf all remaining values are tested. -/
def massTest (f : ℤ → Bool) (need : ℕ) : ℕ → ℤ → ℤ → List ℤ → Bool
  | 0, _, _, xs => xs.length < need || xs.eraseDups.all f
  | n+1, lo, hi, xs =>
    if xs.length < need then true else
      let mid := (lo+hi)/2
      let parts := xs.partition (fun x => x ≤ mid)
      massTest f need n lo mid parts.1 && massTest f need n (mid+1) hi parts.2

theorem massTest_sound {f : ℤ → Bool} {need : ℕ} (hn : 0 < need) (n : ℕ)
    (lo hi : ℤ) (xs : List ℤ) {t : ℤ} (hc : need ≤ xs.count t)
    (h : massTest f need n lo hi xs = true) : f t = true := by
  induction n generalizing lo hi xs with
  | zero =>
    have hlarge : ¬xs.length < need := Nat.not_lt_of_ge (hc.trans List.count_le_length)
    simp only [massTest, decide_eq_false hlarge, Bool.false_or, List.all_eq_true] at h
    exact h t (List.mem_eraseDups.mpr (List.count_pos_iff.mp (by omega : 0 < xs.count t)))
  | succ n ih =>
    have hlarge : ¬xs.length < need := Nat.not_lt_of_ge (hc.trans List.count_le_length)
    simp only [massTest, hlarge, ↓reduceIte, List.partition_eq_filter_filter, Bool.and_eq_true] at h
    by_cases ht : t ≤ (lo+hi)/2
    · exact ih lo _ _ (by rwa [List.count_filter (by simpa using ht)]) h.1
    · exact ih _ hi _ (by rwa [List.count_filter (by simpa using ht)]) h.2

end Reflection019.Extension
