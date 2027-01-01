import CCCross
import CCRestore

namespace CriticalJoin.Restrict.Common
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U A : Finset α}

private theorem omit_pair (size : U.card = 3) {a b : α}
    (au : a ∈ U) (bu : b ∈ U) (ab : a ≠ b) :
    ∃ z ∈ U, U.erase z = {a,b} := by
  have sub : ({a,b} : Finset α) ⊆ U := insert_subset au (singleton_subset_iff.mpr bu)
  have distinct : ({a,b} : Finset α).card = 2 := card_pair_eq_two_iff.mpr ab
  have third : ∃ z ∈ U, z ∉ ({a,b} : Finset α) := by
    by_contra no
    have le : U ⊆ ({a,b} : Finset α) := by
      intro z hz
      by_contra miss
      exact no ⟨z,hz,miss⟩
    have := card_le_card le
    omega
  obtain ⟨z,hz,out⟩ := third
  refine ⟨z,hz,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro y hy
    exact mem_erase.mpr ⟨fun eq => out (eq ▸ hy),sub hy⟩
  · rw [card_erase_of_mem hz,size,distinct]

/-- Fix two opposite contacts before inspecting any row on the chosen side.
Every touching triple must omit the remaining label. Only then is the
opposite side known not to contact that label. -/
private theorem make_end (cv : Covered I F W) (crit : Critical I F W)
    (one : Unsplit I F W)
    (off : ∀ Y, Triple I F W Y → Critical I F (W \ Y) ∧ ¬ Unsplit I F (W \ Y))
    (t : Triple I F W U) (a : Side I F (W \ U) A) (ne : A ≠ W \ U) :
    ∃ C, C ⊆ A ∧ EndSide I F W C := by
  obtain ⟨T,C,u,s,diff,ca,size,least⟩ := pick_small cv off t a ne
  obtain ⟨p,pu,q,qu,pq,pc,qc⟩ := two_contacts cv crit one (triple_sub u) u.1
    (off T u).1 (other_side s diff)
  obtain ⟨z,zu,ez⟩ := omit_pair u.1 pu qu pq
  refine ⟨C,ca,size,T,u,s,z,zu,?_⟩
  intro i hi three
  obtain ⟨ii,x,xc,xf⟩ := mem_active.mp hi
  have v : Triple I F W (F i ∩ W) := ⟨three,i,ii,rfl⟩
  obtain ⟨xw,xu⟩ := mem_sdiff.mp (s.1 xc)
  have xv := mem_inter.mpr ⟨xf,xw⟩
  obtain ⟨a,au,b,bu,ab,av,bv⟩ := cross_two cv crit one off u s least v xc xv
  obtain ⟨w,wu,ew⟩ := omit_pair u.1 au bu ab
  have rep : F i ∩ W = insert x (T.erase w) := by
    rw [ew]
    refine Eq.symm (Finset.eq_of_subset_of_card_le
      (insert_subset xv (insert_subset av (singleton_subset_iff.mpr bv))) ?_)
    have miss : x ∉ ({a,b} : Finset α) := by
      rw [← ew]
      exact fun h => xu (mem_erase.mp h).2
    rw [card_insert_of_notMem miss,card_pair_eq_two_iff.mpr ab,three]
  have absent := no_contact cv crit (off T u).1 s (triple_sub u) xc wu
    (by rw [← rep]; exact v)
  have same : w = z := by
    by_contra diff'
    have pair := mem_erase.mpr ⟨diff',wu⟩
    rw [ez,mem_insert,mem_singleton] at pair
    rcases pair with rfl | rfl
    · exact absent pc
    · exact absent qc
  subst w
  exact ⟨⟨x,xc,rep⟩,absent⟩

/-- Start inside the two separate halves of one cut. Each minimization may
change its witnessing triple. The final active ID sets stay disjoint. -/
theorem two_sides (I : Finset ι) (F : ι → Finset α) (W : Finset α) :
    Target I F W := by
  rintro cv crit one ⟨T,t⟩ off
  obtain ⟨A,a,ne⟩ := proper_split (off T t).2
  have diff : (W \ T) \ A ≠ W \ T := by
    obtain ⟨x,hx⟩ := a.2.1
    intro eq
    have outside : x ∈ (W \ T) \ A := eq.symm ▸ a.1 hx
    exact (mem_sdiff.mp outside).2 hx
  obtain ⟨C,ca,ec⟩ := make_end cv crit one off t a ne
  obtain ⟨D,db,ed⟩ := make_end cv crit one off t (other_side a ne) diff
  exact ⟨C,D,a.2.2.mono ca db,ec,ed⟩

end CriticalJoin.Restrict.Common
