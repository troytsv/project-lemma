module

public import Lemma038.FourArrows

@[expose] public section

namespace AbelianFour
open AbelianTriple

variable {G : Type*} [AddCommGroup G] {S T : Finset G}

/- After i → j → k, the remaining source l has to point to i. -/
private theorem last_link {i j k l x : G} (one : OneOut S T) (inj : NoFork S T)
    (h : Four T i j k l) (hx : x ∈ S)
    (ij : x+(i-j) ∈ S) (jk : x+(j-k) ∈ S) : x+(l-i) ∈ S := by
  obtain ⟨q,⟨hq,ne,lq⟩,_⟩ := one x hx l h.hd
  rcases h.cases q hq with eq|eq|eq|eq <;> subst q
  · exact lq
  · exact (h.ad (inj x hx j h.hb i h.ha l h.hd h.ab h.bd.symm ij lq)).elim
  · exact (h.bd (inj x hx k h.hc j h.hb l h.hd h.bc h.cd.symm jk lq)).elim
  · exact (ne rfl).elim

private theorem finish_cycle {i j k l x : G} (one : OneOut S T) (inj : NoFork S T)
    (h : Four T i j k l) (hx : x ∈ S)
    (ij : x+(i-j) ∈ S) (jk : x+(j-k) ∈ S) : x+(k-l) ∈ S ∧ x+(l-i) ∈ S := by
  have li := last_link one inj h hx ij jk
  exact ⟨last_link one inj h.rot.rot.rot hx li ij,li⟩

theorem cycle (ap : Free S) (n : T.card = 4) (one : OneOut S T) (inj : NoFork S T)
    {x : G} (hx : x ∈ S) :
    ∃ i j k l : G, Four T i j k l ∧ x+(i-j) ∈ S ∧ x+(j-k) ∈ S ∧
      x+(k-l) ∈ S ∧ x+(l-i) ∈ S := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨j,⟨hj,ji,ij⟩,_⟩ := one x hx i hi
  obtain ⟨k,⟨hk,kj,jk⟩,_⟩ := one x hx j hj
  have ik : i ≠ k := by
    rintro rfl
    exact Rows.forbidden ap ij hx (Rows.step_ne x ji.symm) jk (by abel)
  obtain ⟨l,h⟩ := four_extend n hi hj hk ji.symm ik kj.symm
  exact ⟨i,j,k,l,h,ij,jk,finish_cycle one inj h hx ij jk⟩

theorem opposite {i j k l x : G} (ap : Free S) (one : OneOut S T) (inj : NoFork S T)
    (h : Four T i j k l) (hx : x ∈ S)
    (ij : x+(i-j) ∈ S) (kl : x+(k-l) ∉ S) : x+(l-k) ∈ S := by
  obtain ⟨q,⟨hq,ne,jq⟩,_⟩ := one x hx j h.hb
  rcases h.cases q hq with eq|eq|eq|eq <;> subst q
  · exact (Rows.forbidden ap ij hx (Rows.step_ne x h.ab) jq (by abel)).elim
  · exact (ne rfl).elim
  · exact (kl (finish_cycle one inj h hx ij jq).1).elim
  · exact (finish_cycle one inj h.rot.swap.rot.rot.rot hx ij jq).1

end AbelianFour
