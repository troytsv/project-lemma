module

public import Lemma028.SevenMatching
public import Lemma028.SevenSingle
public import Lemma028.Primitive

@[expose] public section

namespace Seven
open Finset Reflection019 Balanced28

theorem parity_split (A : Finset ℤ) (n : A.card=7) :
    ∃ E ⊆ A, 0 < E.card ∧ E.card ≤ 3 ∧ Colour A E ∧ Sync A E := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0<A.card by omega)
  let m := A.gcd (fun z => z-r)
  obtain ⟨hm,common,h0,h7⟩ := Join28.primitive A r hr (by omega)
  let E := evenPart A r m
  have sub : E ⊆ A := filter_subset _ _
  have lo : 0<E.card := h0
  have hi : E.card<A.card := h7
  have recov (a : ℤ) (ha : a ∈ A) : m*((a-r)/m)=a-r :=
    Int.mul_ediv_cancel' (common a ha)
  have col : Colour A E := by
    intro a ha b hb c hc d hd he
    have step : 2*((a-r)/m) - (c-r)/m = 2*((b-r)/m) - (d-r)/m := by
      apply mul_left_cancel₀ hm
      linear_combination 2 * recov a ha - recov c hc - 2 * recov b hb + recov d hd + he
    simp only [E,evenPart,mem_filter,hc,hd,true_and]
    omega
  have syn : Sync A E := by
    intro a ha b hb c hc d hd he
    have step : (b-r)/m - (a-r)/m = (d-r)/m - (c-r)/m := by
      apply mul_left_cancel₀ hm
      linear_combination recov b hb - recov a ha - recov d hd + recov c hc + he
    simp only [E,evenPart,mem_filter,ha,hb,hc,hd,true_and]
    omega
  by_cases le : E.card ≤ 3
  · exact ⟨E,sub,lo,le,col,syn⟩
  have cnt := card_sdiff_of_subset sub
  refine ⟨A \ E,sdiff_subset,by omega,by omega,?_,?_⟩
  · intro a ha b hb c hc d hd he
    simp only [mem_sdiff,hc,hd,true_and,not_congr (col _ ha _ hb _ hc _ hd he)]
  · intro a ha b hb c hc d hd he
    have iff := syn _ ha _ hb _ hc _ hd he
    simp only [mem_sdiff,ha,hb,hc,hd,true_and]
    tauto

def PairCase (A : Finset ℤ) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, u≠v ∧ Full A u v ∧ Full A v u ∧
    ∃ d, v=u+2*d ∧ ThinShape (A \ {u,v}) u v d

theorem parity {A : Finset ℤ} (h : Bad A) : Pressure A ∨ PairCase A := by
  obtain ⟨E,sub,lo,hi,col,syn⟩ := parity_split A h.n
  have cap := h.hi
  have casesE : E.card=1 ∨ E.card=2 ∨ E.card=3 := by omega
  rcases casesE with e|e|e
  · obtain ⟨z,hz⟩ := card_eq_one.mp e
    have here : z ∈ E := by simp [hz]
    exfalso
    apply single h (sub here)
    intro a ha b hb c hc eq
    have q := (col _ ha _ hb _ (sub here) _ hc eq).mp here
    simpa only [hz,mem_singleton] using q
  · rcases h.issue with low|no
    · left
      refine ⟨E,sub,col,?_⟩
      rw [e,h.n]
      norm_num [Nat.choose]
      omega
    · right
      obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp e
      rw [eq] at sub col syn
      have hu : u ∈ A := sub (by simp)
      have hv : v ∈ A := sub (by simp)
      exact ⟨u,hu,v,hv,ne,two_class h no hu hv ne col syn⟩
  · left
    refine ⟨E,sub,col,?_⟩
    rw [e,h.n]
    norm_num [Nat.choose]
    omega

end Seven
