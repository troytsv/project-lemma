import TraceSufficient

/- The family 0000b from Section 2, for arbitrary strength. -/
namespace ShortTrace.Fan
set_option autoImplicit false

variable {q : Nat}

private def line (a b : Fin q) : Word 5 q :=
  fun i => if i = 4 then b else a

def code (a : Fin q) : Code 5 q := (List.finRange q).map (line a)

private theorem last (a b : Fin q) : line a b 4 = b := by simp [line]

private theorem read_last (a : Fin q) (x : Word 5 q) (h : x ∈ code a) :
    line a (x 4) = x := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  rw [last]

private theorem fixed (a : Fin q) (x : Word 5 q) (h : x ∈ code a)
    (i : Fin 5) (e : i ≠ 4) : x i = a := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact ite_eq_right e

theorem all_sizes (q t : Nat) (hq : 2 ≤ q) (a : Fin q) :
    (code a).Nodup ∧ (code a).length = q ∧
    (∀ x ∈ code a, ∀ i, Mark (code a) x i ↔ i ≠ 4) ∧ Traces (code a) t := by
  have unique (x : Word 5 q) (hx : x ∈ code a) (y : Word 5 q) (hy : y ∈ code a)
      (e : x 4 = y 4) : x = y := by
    exact (read_last a x hx).symm.trans ((congrArg (line a) e).trans (read_last a y hy))
  refine ⟨?_,?_,?_,?_⟩
  · unfold code
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange q))
    intro x y _ _ ne eq
    have same := congrFun eq 4
    simp only [last] at same
    exact ne same
  · unfold code
    rw [List.length_map,List.length_finRange]
  · intro x hx i
    constructor
    · rintro ⟨y,hy,ne,e⟩ rfl
      exact ne (unique y hy x hx e)
    · intro hi
      have diff : ∃ b : Fin q, b ≠ x 4 := by
        let u : Fin q := ⟨0,by omega⟩
        let v : Fin q := ⟨1,by omega⟩
        by_cases e : u = x 4
        · refine ⟨v,fun f => ?_⟩
          have bad : (1 : Nat) = 0 := congrArg Fin.val (f.trans e.symm)
          omega
        · exact ⟨u,e⟩
      obtain ⟨b,ne⟩ := diff
      have hb : line a b ∈ code a := List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩
      refine ⟨line a b,hb,?_,(fixed a _ hb i hi).trans (fixed a x hx i hi).symm⟩
      intro eq
      exact ne ((last a b).symm.trans (congrFun eq 4))
  · intro Y _ _ _ sub z d x hx out
    obtain ⟨y,hy,ey⟩ := d 4
    have e : y = z := by
      funext i
      by_cases h : i = 4
      · subst i
        exact ey
      obtain ⟨u,hu,eu⟩ := d i
      exact (fixed a y (sub hy) i h).trans ((fixed a u (sub hu) i h).symm.trans eu)
    subst z
    have miss : (4 : Fin 5) ∉ hits x y := by
      intro h
      exact out ((unique x hx y (sub hy) (scored_iff.mp h)).symm ▸ hy)
    have nd : (4 :: hits x y).Nodup :=
      List.nodup_cons.mpr ⟨miss,List.Nodup.sublist List.filter_sublist (List.nodup_finRange 5)⟩
    have cover : (4 :: hits x y) ⊆ List.finRange 5 := fun _ _ => List.mem_finRange _
    have all : hits y y = List.finRange 5 := by simp [hits]
    refine ⟨y,hy,?_⟩
    unfold agree
    rw [all]
    exact nd.length_le_of_subset cover

end ShortTrace.Fan
