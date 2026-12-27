module

public import Lemma038.StableTally

@[expose] public section

/-! A singleton paying for a triple can afford at most three ordinary rows.
The inverse at the singleton allows just one triple, worth at most two rows. -/
namespace AbelianFour.Stability.Recognition
open AbelianTriple Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T : Finset G}

theorem census (ap : Free S) (n : T.card = 4)
    (sep : Separate T) (cap : Budget S T 4) (R : G → G → G → Prop)
    (inj : ∀ y s z w, R y s z → R y s w → z = w)
    (cheap : ∀ y s z, R y s z → (bill S T y s).card ≤ 3)
    (assign : ∀ x ∈ S, Full S T x → Fork S T x →
      PaidOne S T x ∨ ∃ z, TriplePay S T z x ∧
        ∃ y ∈ S, ∃ s ∈ T, Single S T y s ∧ R y s z) :
    S.card ≤ 5 * (layer S T 1).card := by
  let claims := fun y s => (sums S T).filter (R y s)
  let invoice := fun y s => bill S T y s ∪ (claims y s).biUnion (threes S T)
  let perSum := fun u => (columns S T u).biUnion fun s => invoice (u-s) s
  let rows := (layer S T 1).biUnion perSum
  have bound : ∀ u ∈ layer S T 1, (perSum u).card ≤ 5 := by
    intro u hu
    have aux : ∀ s ∈ columns S T u, (invoice (u-s) s).card ≤ 5 := by
      intro s hc
      obtain ⟨hy,hs,sing⟩ := single_data hu hc
      by_cases live : (claims (u-s) s).Nonempty
      · obtain ⟨z,hz⟩ := live
        have small := cheap (u-s) s z (mem_filter.mp hz).2
        have one : (claims (u-s) s).card ≤ 1 := by
          apply card_le_one.mpr
          intro p hp q hq
          exact inj (u-s) s p q (mem_filter.mp hp).2 (mem_filter.mp hq).2
        have extra := cover_card (claims (u-s) s) (threes S T) 2
          (fun w _ => threes_bound S T w)
        unfold invoice
        exact (card_union_le _ _).trans (by omega)
      · have empty : claims (u-s) s = ∅ := not_nonempty_iff_eq_empty.mp live
        have allowance := cap _ hy _ hs sing
        have ordinary : (bill S T (u-s) s).card ≤ 5 := (bill_bound sing).trans (by omega)
        simpa [invoice, empty] using ordinary
    have total := cover_card _ _ _ aux
    rw [(mem_filter.mp hu).2, one_mul] at total
    exact total
  have collect : ∀ y ∈ S, ∀ s ∈ T, Single S T y s → invoice y s ⊆ rows := by
    intro y hy s hs sing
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
    have hu : y+s ∈ layer S T 1 :=
      mem_filter.mpr ⟨mem_sums.mpr ⟨_,hy,_,hs,rfl⟩,card_eq_one.mpr ⟨s,col⟩⟩
    intro w hw
    refine mem_biUnion.mpr ⟨_,hu,mem_biUnion.mpr ⟨s,hc,?_⟩⟩
    rwa [add_sub_cancel_right]
  have charge : ∀ x ∈ S, (Full S T x → Fork S T x) → block S T x ⊆ rows := by
    intro x hx why
    by_cases full : Full S T x
    · have fork := why full
      rcases assign x hx full fork with ⟨y,hy,s,hs,sing,p,hp,d⟩|⟨z,d,y,hy,s,hs,sing,r⟩
      · have f : x ∈ forkRows S T y s := mem_filter.mpr ⟨hx,full,fork,p,hp,d⟩
        intro w hw
        have h : w ∈ bill S T y s := mem_union_right _ (mem_biUnion.mpr ⟨x,f,hw⟩)
        exact collect y hy s hs sing (mem_union_left _ h)
      · have f : x ∈ tripleRows S T z := mem_filter.mpr ⟨hx,full,d⟩
        have hz : z ∈ claims y s := by
          obtain ⟨_,p,_,hp,e,_⟩ := d
          exact mem_filter.mpr ⟨mem_sums.mpr ⟨x,hx,p,hp,e.symm⟩,r⟩
        intro w hw
        exact collect y hy s hs sing (mem_union_right _
          (mem_biUnion.mpr ⟨z,hz,mem_biUnion.mpr ⟨x,f,hw⟩⟩))
    have unpaired : ∃ s ∈ T, Single S T x s := by
      by_contra bad
      apply full
      intro s hs
      by_contra alone
      exact bad ⟨s,hs,fun p hp ne e => alone ⟨p,hp,ne,e⟩⟩
    obtain ⟨s,hs,sing⟩ := unpaired
    exact fun _ hw => collect x hx s hs sing (mem_union_left _ (mem_union_left _ hw))
  have covered : S ⊆ rows := by
    intro x hx
    by_cases why : Full S T x → Fork S T x
    · exact charge x hx why (mem_insert_self _ _)
    have full : Full S T x := Classical.byContradiction fun f => why (fun h => (f h).elim)
    obtain ⟨y,hy,p,hp,d⟩ := cycle_pays ap n sep hx full (fun f => why (fun _ => f))
    have aim : Full S T y → Fork S T y := by
      intro hy'
      obtain ⟨k,l,q,h,a,b⟩ := d.incoming hy'
      exact ⟨p,k,l,q,h,a,b⟩
    have paid : x ∈ directRows S T y := mem_filter.mpr ⟨hx,p,hp,d⟩
    exact charge y hy aim (mem_insert_of_mem paid)
  rw [Nat.mul_comm 5]
  exact (card_le_card covered).trans (cover_card _ _ _ bound)

end AbelianFour.Stability.Recognition
