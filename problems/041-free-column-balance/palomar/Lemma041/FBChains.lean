module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
A symmetric-chain decomposition in the form needed to extend an antichain.
Use the classical induction of de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk.
-/

namespace FreeBalance
open Finset
variable {α : Type*}

/-- Record only the upper rank of each chain and moves upwards. -/
private def Towers (s : Finset α) : Prop :=
  ∃ (ι : Type) (tag : Finset α → ι) (high : ι → ℕ),
    (∀ x ⊆ s, x.card ≤ high (tag x) ∧ s.card ≤ x.card + high (tag x)) ∧
    (∀ x ⊆ s, ∀ y ⊆ s, tag x = tag y → x.card ≤ y.card → x ⊆ y) ∧
    (∀ x ⊆ s, ∀ k, x.card ≤ k → k ≤ high (tag x) →
      ∃ y ⊆ s, tag y = tag x ∧ y.card = k)

private theorem towers (s : Finset α) : Towers s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, fun _ => (), fun _ => 0, ?_, ?_, ?_⟩
    · intro x hx
      simp [Finset.subset_empty.mp hx]
    · intro x hx y _ _ _
      simp [Finset.subset_empty.mp hx]
    · intro x hx k _ hk
      exact ⟨∅, Subset.rfl, rfl, (Nat.eq_zero_of_le_zero hk).symm⟩
  | @insert a s ha ih =>
    obtain ⟨ι, f, h, bounds, mono, lift⟩ := ih
    let g : Finset α → ι × Bool := fun x =>
      (f (x.erase a), decide (a ∈ x ∧ (x.erase a).card < h (f (x.erase a))))
    let b : ι × Bool → ℕ := fun z => if z.2 then h z.1 else h z.1 + 1
    have miss (x : Finset α) (hx : x ⊆ s) : a ∉ x := fun e => ha (hx e)
    have plain (x : Finset α) (hx : x ⊆ s) : g x = (f x,false) := by
      simp [g, miss x hx]
    have above (x : Finset α) (hx : x ⊆ s) :
        g (insert a x) = (f x, decide (x.card < h (f x))) := by
      simp [g, miss x hx]
    have cut (x : Finset α) (hx : x ⊆ insert a s) :
        x ⊆ s ∨ ∃ y ⊆ s, x = insert a y := by
      by_cases he : a ∈ x
      · refine Or.inr ⟨x.erase a, ?_, (insert_erase he).symm⟩
        intro z hz
        obtain ⟨hne,hz'⟩ := mem_erase.mp hz
        exact (mem_insert.mp (hx hz')).resolve_left hne
      · left
        intro z hz
        exact (mem_insert.mp (hx hz)).resolve_left (by rintro rfl; contradiction)
    have l (x : Finset α) (hx : x ⊆ s) : x ⊆ insert a s :=
      hx.trans (subset_insert _ _)
    have r (x : Finset α) (hx : x ⊆ s) : insert a x ⊆ insert a s :=
      insert_subset_insert a hx
    refine ⟨ι × Bool, g, b, ?_, ?_, ?_⟩
    · intro x hx
      rw [card_insert_of_notMem ha]
      rcases cut x hx with h0 | ⟨y,hy,rfl⟩
      · rw [plain x h0]
        have := bounds x h0
        simp only [b, Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [above y hy, card_insert_of_notMem (miss y hy)]
        have := bounds y hy
        simp only [b, decide_eq_true_eq]
        split <;> omega
    · intro x hx y hy
      rcases cut x hx with hx' | ⟨u,hu,rfl⟩ <;>
        rcases cut y hy with hy' | ⟨v,hv,rfl⟩
      · rw [plain x hx', plain y hy']
        exact fun e => mono x hx' y hy' (congrArg Prod.fst e)
      · rw [plain x hx', above v hv]
        intro e _
        have ef : f x = f v := congrArg Prod.fst e
        have eq : false = decide (v.card < h (f v)) := congrArg Prod.snd e
        have hn : ¬v.card < h (f v) := by simpa using eq.symm
        have h1 := (bounds x hx').1
        rw [ef] at h1
        exact (mono x hx' v hv ef (by omega)).trans (subset_insert _ _)
      · rw [above u hu, plain y hy', card_insert_of_notMem (miss u hu)]
        intro e hle
        have ef : f u = f y := congrArg Prod.fst e
        have eq : decide (u.card < h (f u)) = false := congrArg Prod.snd e
        have hn : ¬u.card < h (f u) := by simpa using eq
        have h1 := (bounds y hy').1
        rw [← ef] at h1
        omega
      · rw [above u hu, above v hv, card_insert_of_notMem (miss u hu),
          card_insert_of_notMem (miss v hv)]
        intro e hle
        exact insert_subset_insert a (mono u hu v hv (congrArg Prod.fst e) (by omega))
    · intro x hx k
      rcases cut x hx with hx' | ⟨u,hu,rfl⟩
      · rw [plain x hx']
        intro hle htop
        change k ≤ h (f x) + 1 at htop
        by_cases hk : k ≤ h (f x)
        · obtain ⟨y,hy,he,hyc⟩ := lift x hx' k hle hk
          exact ⟨y, l y hy, by rw [plain y hy,he], hyc⟩
        · obtain ⟨y,hy,he,hyc⟩ := lift x hx' (h (f x)) (bounds x hx').1 le_rfl
          refine ⟨insert a y, r y hy, ?_, ?_⟩
          · simp [above y hy, he, hyc]
          · rw [card_insert_of_notMem (miss y hy), hyc]
            omega
      · rw [above u hu, card_insert_of_notMem (miss u hu)]
        intro hle htop
        have hb := (bounds u hu).1
        by_cases hh : u.card < h (f u)
        · simp only [b, hh, decide_true, ↓reduceIte] at htop
          obtain ⟨y,hy,he,hyc⟩ := lift u hu (k-1) (by omega) (by omega)
          have ht : y.card < h (f u) := by omega
          refine ⟨insert a y, r y hy, ?_, ?_⟩
          · simp [above y hy,he,hh,ht]
          · rw [card_insert_of_notMem (miss y hy)]
            omega
        · simp only [b, hh, decide_false, Bool.false_eq_true, ↓reduceIte] at htop
          exact ⟨insert a u, r u hu, above u hu, by
            rw [card_insert_of_notMem (miss u hu)]; omega⟩

/-- Extend incomparable sets to distinct sets of one specified size. -/
theorem level {ι : Type*} (s : Finset α) (A : ι → Finset α) (k : ℕ)
    (within : ∀ i, A i ⊆ s)
    (anti : ∀ i j, A i ⊆ A j → i = j)
    (below : ∀ i, (A i).card ≤ k)
    (room : ∀ i, (A i).card + k ≤ s.card) :
    ∃ B : ι → Finset α, Function.Injective B ∧
      ∀ i, A i ⊆ B i ∧ B i ⊆ s ∧ (B i).card = k := by
  obtain ⟨_, f, h, bounds, mono, lift⟩ := towers s
  have hb (i : ι) : k ≤ h (f (A i)) := by
    have hi := (bounds (A i) (within i)).2
    have hr := room i
    omega
  choose B sub tag card using fun i => lift (A i) (within i) k (below i) (hb i)
  refine ⟨B, ?_, fun i => ⟨mono _ (within i) _ (sub i) (tag i).symm
    ((card i).symm ▸ below i), sub i, card i⟩⟩
  intro i j he
  have hf : f (A i) = f (A j) := by rw [← tag i, ← tag j, he]
  rcases le_total (A i).card (A j).card with hl|hl
  · exact anti i j (mono _ (within i) _ (within j) hf hl)
  · exact (anti j i (mono _ (within j) _ (within i) hf.symm hl)).symm

end FreeBalance
