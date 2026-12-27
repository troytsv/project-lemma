module

public import Lemma038.StableBill
public import Lemma038.StableSeparate

@[expose] public section

/-! Every row is covered. A singleton names both its row and its lone
column, while a triple recovers the charged row by the missing shift. -/
namespace AbelianFour.Stability
open AbelianTriple Finset
open scoped Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T : Finset G} {x y s z : G}

/-- The cost of a singleton in addition to its own row. -/
def Budget (S T : Finset G) (k : ℕ) : Prop :=
  ∀ y ∈ S, ∀ s ∈ T, Single S T y s →
    (Cslot S T y s).card + 2 * (Vslot S T y s).card ≤ k

def cover (S T : Finset G) : Finset G :=
  (layer S T 1).biUnion (ones S T) ∪ (layer S T 3).biUnion (threes S T)

lemma single_data (hz : z ∈ layer S T 1) (hc : s ∈ columns S T z) :
    z-s ∈ S ∧ s ∈ T ∧ Single S T (z-s) s := by
  obtain ⟨hs,hy⟩ := mem_columns.mp hc
  refine ⟨hy,hs,?_⟩
  intro p hp ne e
  rw [← add_sub_assoc,sub_add_cancel] at e
  have two : p ∈ columns S T z := mem_columns.mpr ⟨hp,e⟩
  exact ne (card_le_one.mp (le_of_eq (mem_filter.mp hz).2) s hc p two)

lemma insert_bill (hy : y ∈ S) (hs : s ∈ T) (sing : Single S T y s) :
    bill S T y s ⊆ cover S T := by
  have hc : s ∈ columns S T (y+s) := mem_columns.mpr ⟨hs,by simpa using hy⟩
  have col : columns S T (y+s) = {s} := by
    ext p
    rw [mem_singleton]
    constructor
    · intro hp
      by_contra ne
      obtain ⟨h,pay⟩ := mem_columns.mp hp
      exact sing p h (Ne.symm ne) (by rwa [← add_sub_assoc])
    · rintro rfl
      exact hc
  have hz : y+s ∈ layer S T 1 :=
    mem_filter.mpr ⟨mem_sums.mpr ⟨_,hy,_,hs,rfl⟩,card_eq_one.mpr ⟨s,col⟩⟩
  intro x hx
  apply mem_union_left
  refine mem_biUnion.mpr ⟨_,hz,mem_biUnion.mpr ⟨s,hc,?_⟩⟩
  rwa [add_sub_cancel_right]

private lemma block_covered (ap : Free S) (ft : Free T) (hx : x ∈ S)
    (why : Full S T x → Fork S T x) : block S T x ⊆ cover S T := by
  by_cases full : Full S T x
  · have fork := why full
    rcases fork_pays ap ft hx full fork with ⟨y,hy,s,hs,sing,p,hp,d⟩|⟨z,hz,d⟩
    · have f : x ∈ forkRows S T y s := mem_filter.mpr ⟨hx,full,fork,p,hp,d⟩
      intro w hw
      exact insert_bill hy hs sing (mem_union_right _ (mem_biUnion.mpr ⟨x,f,hw⟩))
    · have f : x ∈ tripleRows S T z := mem_filter.mpr ⟨hx,full,d⟩
      intro w hw
      exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_biUnion.mpr ⟨x,f,hw⟩⟩)
  have unpaired : ∃ s ∈ T, Single S T x s := by
    by_contra bad
    apply full
    intro s hs
    by_contra alone
    exact bad ⟨s,hs,fun p hp ne e => alone ⟨p,hp,ne,e⟩⟩
  obtain ⟨s,hs,sing⟩ := unpaired
  exact fun _ hw => insert_bill hx hs sing (mem_union_left _ hw)

theorem all_covered (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sep : Separate T) : S ⊆ cover S T := by
  intro x hx
  by_cases why : Full S T x → Fork S T x
  · exact block_covered ap ft hx why (mem_insert_self _ _)
  have full : Full S T x := Classical.byContradiction fun f => why (fun h => (f h).elim)
  obtain ⟨y,hy,p,hp,d⟩ := cycle_pays ap n sep hx full (fun f => why (fun _ => f))
  have aim : Full S T y → Fork S T y := by
    intro hy'
    obtain ⟨k,l,q,h,a,b⟩ := d.incoming hy'
    exact ⟨p,k,l,q,h,a,b⟩
  have paid : x ∈ directRows S T y := mem_filter.mpr ⟨hx,p,hp,d⟩
  exact block_covered ap ft hy aim (mem_insert_of_mem paid)

theorem tally {k : ℕ} (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sep : Separate T) (cap : Budget S T k) :
    S.card ≤ (1+k) * (layer S T 1).card + 2 * (layer S T 3).card := by
  have bound : ∀ z ∈ layer S T 1, (ones S T z).card ≤ 1+k := by
    intro z hz
    have aux : ∀ s ∈ columns S T z, (bill S T (z-s) s).card ≤ 1+k := by
      intro s hc
      obtain ⟨hy,hs,sing⟩ := single_data hz hc
      have c := cap _ hy _ hs sing
      exact (bill_bound sing).trans (by omega)
    have L := cover_card _ _ _ aux
    rw [(mem_filter.mp hz).2,one_mul] at L
    exact L
  apply (card_le_card (all_covered ap ft n sep)).trans
  unfold cover
  rw [Nat.mul_comm (1+k),Nat.mul_comm 2]
  exact (card_union_le _ _).trans (Nat.add_le_add (cover_card _ _ _ bound)
    (cover_card _ _ _ (fun z _ => threes_bound S T z)))

theorem basic_budget (S : Finset G) (n : T.card = 4) : Budget S T 9 := by
  intro y _ s hs _
  have L := card_filter_le (T.erase s) (C S T y)
  have R := card_filter_le (T.erase s) (V S T y s)
  have H := card_erase_of_mem hs
  unfold Cslot Vslot
  omega

theorem gap44 (ap : Free S) (ft : Free T) (n : T.card = 4) (off : ¬ Rectangle T) :
    S.card ≤ 44 * ((sums S T).card - 2 * S.card) := by
  have coarse := tally ap ft n (separate_of_not_rectangle ft n off) (basic_budget S n)
  obtain ⟨one,three⟩ := budgets ap ft n
  omega

end
end AbelianFour.Stability
