module
public import Mills017.Place
public import Mills017.Petals
public import Mills017.Extension

@[expose] public section
open Finset L14

namespace Mills017

private theorem scaled_load (s : Finset Edge) (w : Edge → ℝ) (i : Fin 14) :
    load s (fun p => 21 * w p) i = 21 * load s w i := by
  classical
  simp only [load, Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp

/-- Every positive optimal fractional matching on fourteen vertices is a single
vertex relabelling of Barker's weighted construction. -/
theorem barker_unique (s : Finset Edge) (w : Edge → ℝ) (hi : Intersecting s)
    (hw : ∀ p ∈ s, 0 < w p) (hc : ∀ i, load s w i ≤ 1)
    (hm : (∑ p ∈ s, w p) = 23 / 7) :
    ∃ e : Equiv.Perm (Fin 14), s = witness.map e.finsetCongr.toEmbedding ∧
      ∀ p ∈ witness, 21 * w (e.finsetCongr p) = (witnessWeight p : ℝ) := by
  classical
  let v := fun p => 21 * w p
  have vm : (∑ p ∈ s, v p) = 69 := by
    change (∑ p ∈ s, 21 * w p) = 69
    rw [← Finset.mul_sum, hm]; norm_num
  have vc i : load s v i ≤ 21 := by
    change load s (fun p => 21 * w p) i ≤ _
    rw [scaled_load]; linarith [hc i]
  have vp p (hp : p ∈ s) : 0 < v p := mul_pos (by norm_num) (hw p hp)
  obtain ⟨t,u,sub,small,pos,mass,cap⟩ := sparse s v hi (fun p hp => (vp p hp).le) vm (by norm_num)
  let z : EqualityData := ⟨t,u,small,fun p hp q hq => hi p (sub hp) q (sub hq),
    pos,mass,fun i => (cap i).trans (vc i)⟩
  obtain ⟨f,g,quint,_,_,d,_⟩ := z.extremalRanks
  obtain ⟨P⟩ := z.splitParts
  obtain ⟨e,copy⟩ := P.supportCopy (z.shape_counts d f g quint).2.2
  let r := s.map e.finsetCongr.symm.toEmbedding
  let u' := fun p => v (e.finsetCongr p)
  have rmem (p : Edge) : p ∈ r ↔ e.finsetCongr p ∈ s := mem_map_equiv
  have ri : Intersecting r := by
    intro p hp q hq
    obtain ⟨x,hx⟩ := hi _ ((rmem p).mp hp) _ ((rmem q).mp hq)
    refine ⟨e.symm x,mem_inter.mpr ⟨?_,?_⟩⟩
    · exact mem_map_equiv.mp (mem_inter.mp hx).1
    · exact mem_map_equiv.mp (mem_inter.mp hx).2
  have rm : (∑ p ∈ r, u' p) = 69 := by
    simpa only [r,u',sum_map,Function.Embedding.coeFn_mk,Equiv.apply_symm_apply] using vm
  have rc (i : Fin 14) : load r u' i ≤ 21 := by
    have eq : load r u' i = load s v (e i) := by
      simp only [load,r,sum_map,u',Function.Embedding.coeFn_mk,
        Equiv.apply_symm_apply]
      apply sum_congr rfl
      intro p _
      change (if i ∈ e.symm.finsetCongr p then v p else 0) = _
      simp only [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_symm]
    rw [eq]; exact vc _
  have rs := canonicalOptimal r u' ri (fun p hp => (rmem p).mpr (sub (copy p hp)))
    (fun p hp => vp _ ((rmem p).mp hp)) rm rc
  refine ⟨e,?_,rs.2⟩
  ext p
  rw [mem_map_equiv]
  change p ∈ s ↔ e.finsetCongr.symm p ∈ witness
  rw [← rs.1,rmem,Equiv.apply_symm_apply]

end Mills017
