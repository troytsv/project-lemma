module

public import Lemma030.Correlation

@[expose] public section

/-!
Two fixed points b and v control both the pairs of difference v-b
and the pairs of sum b+v. Counting their endpoints bounds X.
-/

namespace Reflection
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G}

def partners (B : Finset G) (t : G) := {a ∈ B | t-a ∈ B}

def c (B : Finset G) (t : G) := (partners B t).card

omit [AddCommGroup G] in
lemma paired (u : G → G) (hu : Function.Involutive u) (S : Finset G)
    (hc : ∀ a ∈ S, u a ∈ S) (hn : ∀ a ∈ S, u a ≠ a) : Even S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | ⟨a,ha⟩
    · simp [he]
    have hb := hc a ha
    have hba := hn a ha
    have hb' := mem_erase.mpr ⟨hba,hb⟩
    have hs : (S.erase a).erase (u a) ⊂ S :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset ha)
    have hsub : (S.erase a).erase (u a) ⊆ S := hs.1
    have hclose : ∀ x ∈ (S.erase a).erase (u a), u x ∈ (S.erase a).erase (u a) := by
      intro x hx
      simp only [mem_erase] at hx ⊢
      refine ⟨fun he => hx.2.1 (hu.injective he), ?_, hc _ hx.2.2⟩
      exact fun he => hx.1 ((hu x).symm.trans (congrArg u he))
    obtain ⟨m,hm⟩ := ih _ hs hclose (fun x hx => hn x (hsub hx))
    have := card_erase_add_one hb'
    have := card_erase_add_one ha
    exact ⟨m+1, by omega⟩

lemma c_diag (h : Free B) {b : G} (hb : b ∈ B) : c B (b+b) = 1 := by
  have he : partners B (b+b) = {b} := by
    ext a
    simp only [partners, mem_filter, mem_singleton]
    constructor
    · rintro ⟨ha,hc⟩
      exact h _ ha _ hb _ hc (by abel)
    · rintro rfl
      simpa using hb
  rw [c, he, card_singleton]

lemma c_even (h : Free B) {b v : G} (hb : b ∈ B) (hv : v ∈ B) (hne : v ≠ b) :
    Even (c B (b+v)) := by
  apply paired (fun a => b+v-a) (fun a => by simp)
  · intro a ha
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hc, by simpa using ha⟩
  · intro a ha he
    have he' : b+v = a+a := sub_eq_iff_eq_add.mp he
    have ha' := (mem_filter.mp ha).1
    exact hne ((h _ hv _ ha' _ hb ((add_comm v b).trans he')).trans
      (h _ hb _ ha' _ hv he').symm)

lemma packing (h : Free B) {b v : G} (hb : b ∈ B) (hv : v ∈ B) (hne : v ≠ b) :
    2 * r B (v-b) + c B (b+v) ≤ B.card + 2 := by
  let T := tails B (v-b) ∪ tails B (-(v-b))
  have hd := sub_ne_zero.mpr hne
  have hj : Disjoint (tails B (v-b)) (tails B (-(v-b))) := by
    apply disjoint_left.mpr
    intro a ha hc
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact no_both h hd ha (mem_filter.mp hc).2 hp
  have ht : T.card = 2*r B (v-b) := by
    unfold T
    rw [card_union_of_disjoint hj]
    change r B (v-b) + r B (-(v-b)) = _
    rw [r_neg, two_mul]
  have hs : T ∩ partners B (b+v) ⊆ {b,v} := by
    intro a ha
    obtain ⟨ht,ha⟩ := mem_inter.mp ha
    have hc := (mem_filter.mp ha).2
    rw [mem_insert, mem_singleton]
    rcases mem_union.mp ht with hp|hm
    · have he := h _ (mem_filter.mp hp).2 _ hv _ hc (by abel)
      exact Or.inl (add_right_cancel (show a+(v-b) = b+(v-b) by rw [he]; abel))
    · have he := h _ (mem_filter.mp hm).2 _ hb _ hc (by abel)
      exact Or.inr (add_right_cancel (show a+ -(v-b) = v+ -(v-b) by rw [he]; abel))
  have hu : T ∪ partners B (b+v) ⊆ B :=
    union_subset (union_subset (tail_sub _ _) (tail_sub _ _)) (filter_subset _ _)
  have hi := card_le_card hs
  simp [hne.symm] at hi
  rw [← ht, c, ← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card hu) hi

lemma row (h : Free B) {b : G} (hb : b ∈ B) :
    ∑ v ∈ B.erase b, c B (b+v) + 1 =
      ∑ v ∈ B.erase b, r B (v-b) + B.card := by
  have hc := sum_erase_add B (fun v => c B (b+v)) hb
  have hr := sum_erase_add B (fun v => r B (v-b)) hb
  rw [c_diag h hb] at hc
  rw [sub_self, show r B 0 = B.card by simp [r]] at hr
  rw [hc,hr]
  simp only [c, partners, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← r_neg]
  simp only [r, card_filter]
  exact sum_congr rfl fun a _ => by rw [show b+a-v = a+ -(v-b) by abel]

lemma X_rows (B : Finset G) :
    X B = ∑ b ∈ B, ∑ v ∈ B.erase b, r B (v-b) := by
  have hw := diff_weight B (r B)
  have he : ∑ b ∈ B, ∑ v ∈ B, r B (v-b) =
      ∑ b ∈ B, ((∑ v ∈ B.erase b, r B (v-b)) + r B 0) := by
    refine sum_congr rfl fun b hb => ?_
    simpa using (sum_erase_add B (fun v => r B (v-b)) hb).symm
  rw [he, sum_add_distrib, sum_const, smul_eq_mul] at hw
  unfold X
  simp only [sq]
  omega

lemma pack_bound (h : Free B) {K L : ℕ} (hk : B.card + 2 ≤ 2*K+1)
    (hl : 2*K*(B.card-1)+1 < B.card+3*(L+1)) : X B ≤ B.card * L := by
  have hi : ∀ b ∈ B, ∑ v ∈ B.erase b, r B (v-b) ≤ L := by
    intro b hb
    have hw : ∀ v ∈ B.erase b, 2*r B (v-b) + c B (b+v) ≤ 2*K := by
      intro v hv
      obtain ⟨hn,hv⟩ := mem_erase.mp hv
      have := packing h hb hv hn
      obtain ⟨m,hm⟩ := c_even h hb hv hn
      omega
    have hp := sum_le_sum hw
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, card_erase_of_mem hb,
      mul_comm (B.card-1)] at hp
    have := row h hb
    omega
  rw [X_rows]
  simpa using sum_le_sum hi

end Reflection
