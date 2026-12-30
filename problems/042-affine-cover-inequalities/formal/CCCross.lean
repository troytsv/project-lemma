import CCSmall

namespace CriticalJoin.Restrict.Common
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U V C : Finset α}

theorem triple_sub (u : Triple I F W U) : U ⊆ W := by
  obtain ⟨i,_,e⟩ := u.2
  rw [← e]
  exact inter_subset_right

/-- Every surviving label of a row active on the side stays on that side. -/
private theorem stay (s : Side I F W C) {i : ι} (hi : i ∈ active I F C)
    {x : α} (hw : x ∈ W) (hf : x ∈ F i) : x ∈ C := by
  by_contra miss
  exact disjoint_left.mp s.2.2 hi
    (mem_active.mpr ⟨(mem_active.mp hi).1,x,mem_sdiff.mpr ⟨hw,miss⟩,hf⟩)

/-- Off V, the original row witnessing U can meet at most one half of a split. -/
private theorem opposite (u : Triple I F W U) (bad : ¬ Unsplit I F (W \ V)) :
    ∃ H, Side I F (W \ V) H ∧ H ≠ W \ V ∧ Disjoint H U := by
  obtain ⟨A,a,ne⟩ := proper_split bad
  obtain ⟨i,hi,e⟩ := u.2
  have uf : U ⊆ F i := by rw [← e]; exact inter_subset_left
  by_cases present : i ∈ active I F A
  · refine ⟨_,other_side a ne,?_,disjoint_left.mpr ?_⟩
    · obtain ⟨x,hx⟩ := a.2.1
      intro all
      have outside : x ∈ (W \ V) \ A := all.symm ▸ a.1 hx
      exact (mem_sdiff.mp outside).2 hx
    · intro y hy yu
      exact (mem_sdiff.mp hy).2 (stay a present (mem_sdiff.mp hy).1 (uf yu))
  · refine ⟨A,a,ne,disjoint_left.mpr ?_⟩
    exact fun y hy yu => present (mem_active.mpr ⟨hi,y,hy,uf yu⟩)

/-- A triple V meeting a minimal side C off U must contain two labels of U.
The connecting side used to apply two_contacts is the intersection of the
opposite halves of two different cuts. -/
theorem cross_two (cv : Covered I F W) (crit : Critical I F W)
    (one : Unsplit I F W)
    (off : ∀ Y, Triple I F W Y → Critical I F (W \ Y) ∧ ¬ Unsplit I F (W \ Y))
    (u : Triple I F W U) (s : Side I F (W \ U) C)
    (least : ∀ Y H, Triple I F W Y → Side I F (W \ Y) H →
      H ≠ W \ Y → H ⊆ C → C ⊆ H)
    (v : Triple I F W V) {x : α} (xc : x ∈ C) (xv : x ∈ V) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ a ∈ V ∧ b ∈ V := by
  obtain ⟨H,h,hn,hu⟩ := opposite u (off V v).2
  let J := (W \ U) \ C
  have survives : ∀ {y}, y ∈ J → y ∉ V := by
    obtain ⟨i,hi,e⟩ := v.2
    have vf : V ⊆ F i := by rw [← e]; exact inter_subset_left
    intro y yj yv
    exact disjoint_left.mp s.2.2 (mem_active.mpr ⟨hi,x,xc,vf xv⟩)
      (mem_active.mpr ⟨hi,y,yj,vf yv⟩)
  have live : (H ∩ J).Nonempty := by
    by_contra empty
    have sub : H ⊆ C := by
      intro y yh
      have outside : y ∈ W \ U :=
        mem_sdiff.mpr ⟨(mem_sdiff.mp (h.1 yh)).1,disjoint_left.mp hu yh⟩
      by_contra miss
      exact empty ⟨y,mem_inter.mpr ⟨yh,mem_sdiff.mpr ⟨outside,miss⟩⟩⟩
    have xh := least V H v h hn sub xc
    exact (mem_sdiff.mp (h.1 xh)).2 xv
  have ks : Side I F (W \ U) (H ∩ J) := by
    refine ⟨Subset.trans inter_subset_right sdiff_subset,live,disjoint_left.mpr ?_⟩
    intro j hj jo
    obtain ⟨ji,y,yout,yf⟩ := mem_active.mp jo
    obtain ⟨yy,ynk⟩ := mem_sdiff.mp yout
    have jJ : j ∈ active I F J := active_mono inter_subset_right hj
    have ync : y ∉ C := fun yc =>
      disjoint_left.mp s.2.2 (mem_active.mpr ⟨ji,y,yc,yf⟩) jJ
    have yJ : y ∈ J := mem_sdiff.mpr ⟨yy,ync⟩
    have yH := stay h (active_mono inter_subset_left hj)
      (mem_sdiff.mpr ⟨(mem_sdiff.mp yy).1,survives yJ⟩) yf
    exact ynk (mem_inter.mpr ⟨yH,yJ⟩)
  have forced : ∀ y ∈ U, Contact I F (H ∩ J) y → y ∈ V := by
    rintro y yu ⟨j,hj,yj⟩
    by_contra miss
    have yH := stay h (active_mono inter_subset_left hj)
      (mem_sdiff.mpr ⟨triple_sub u yu,miss⟩) yj
    exact disjoint_left.mp hu yH yu
  obtain ⟨p,pu,q,qu,pq,pc,qc⟩ := two_contacts cv crit one (triple_sub u) u.1 (off U u).1 ks
  exact ⟨p,pu,q,qu,pq,forced p pu pc,forced q qu qc⟩

end CriticalJoin.Restrict.Common
