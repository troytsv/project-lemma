module

public import Deletion019.BadRows

@[expose] public section

namespace SharedD

open Finset Modular019 Score27Path
open Score27Pilot.E (W evalK disjoint same same_zero)

structure Cut where
  v : ℕ
  skip : List ℕ
  lines : List W

def kept (c : Cut) : List ℕ :=
  (List.range 36).filter (fun i => i/6 != c.v && i%6 != c.v && !c.skip.contains i)

def accepts (T : List W) (C : Rejects) (c : Cut) : Bool :=
  c.v < 6 && 22 < (kept c).toFinset.card &&
  (kept c).all fun i => (kept c).all fun j =>
    !(i < j && disjoint i j) || c.lines.any (same (row T i j)) || bad T C (row T i j)

variable {K : Type} [Field K] [DecidableEq K] {T : List W} {x y : K}

theorem kept_mem {c : Cut} {i : ℕ} (h : i ∈ (kept c).toFinset) :
    i<36 ∧ i/6 ≠ c.v ∧ i%6 ≠ c.v := by
  simp only [List.mem_toFinset,kept,List.mem_filter,List.mem_range,
    Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨h.1,h.2.1⟩

theorem Sat.erased (H : Sat T x y) {v i : ℕ} (hv : v<6) (hi : i<6)
    (hne : i ≠ v) : point T x y i ∈ (chart K T x y).erase (point T x y v) :=
  mem_erase.mpr ⟨fun he => hne (H.inj hi hv he),point_mem hi⟩

theorem Sat.more (H : Sat T x y) (c : Cut) (hv : c.v < 6) (hn : 22 < (kept c).toFinset.card) :
    ∃ i ∈ (kept c).toFinset, ∃ j ∈ (kept c).toFinset, i<j ∧ val T x y i = val T x y j := by
  have map : Set.MapsTo (val T x y) (kept c).toFinset
      (reflections ((chart K T x y).erase (point T x y c.v))) := by
    intro i hi
    obtain ⟨hm,ha,hb⟩ := kept_mem hi
    exact mem_reflections.mpr ⟨_,H.erased hv (by omega) ha,_,H.erased hv (by omega) hb,rfl⟩
  have bound : (reflections ((chart K T x y).erase (point T x y c.v))).card <
      (kept c).toFinset.card := by
    have he := (Score27.physical_equality _ H.card H.free H.small H.heavy).2 _
      (point_mem (T:=T) (x:=x) (y:=y) hv)
    change (reflections ((chart K T x y).erase (point T x y c.v))).card = 22 at he
    rwa [he]
  obtain ⟨i,hi,j,hj,hne,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to bound map
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact ⟨i,hi,j,hj,lt,h⟩
  · exact ⟨j,hj,i,hi,gt,h.symm⟩

theorem Sat.line (H : Sat T x y) (p : ℕ) [CharP K p] (hp : p=0 ∨ 29 ≤ p)
    {C : Rejects} {c : Cut} (h : accepts T C c = true) :
    ∃ r ∈ c.lines, evalK K r x y = 0 := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hv,hn⟩,h⟩ := h
  obtain ⟨i,hi,j,hj,hlt,he⟩ := H.more c hv hn
  have hdis := (H.collision (kept_mem hi).1 (kept_mem hj).1 hlt.ne he).1
  have hc := h i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
  simp only [hlt,decide_true,hdis,Bool.true_and,Bool.not_true,
    Bool.false_or,Bool.or_eq_true] at hc
  have hz := (row_zero T x y i j).mpr he
  obtain ⟨r,hr,hs⟩ := List.any_eq_true.mp (hc.resolve_right (H.no_bad p hp hz))
  exact ⟨r,hr,same_zero p hp hs hz⟩

#print axioms Sat.more
#print axioms Sat.line
end SharedD
