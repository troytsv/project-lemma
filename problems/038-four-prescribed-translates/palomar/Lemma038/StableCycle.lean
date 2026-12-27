module

public import Lemma038.StableRow

@[expose] public section

/-! Charging a full row without a fork to the other row of a double sum. -/
namespace AbelianFour.Stability
open AbelianTriple

variable {G : Type*} [AddCommGroup G] {S T : Finset G} {x i j k l : G}

private lemma unique_in (n : T.card = 4) (nf : ¬ Fork S T x)
    (hi : i ∈ T) (hj : j ∈ T) (ne : i ≠ j) (ij : x+(i-j) ∈ S) :
    OnlyIn S T x i j := by
  intro p hp pj edge
  by_contra pi
  obtain ⟨d,h⟩ := four_extend n hj hi hp ne.symm pj.symm (Ne.symm pi)
  exact nf ⟨j,i,p,d,h,ij,edge⟩

private lemma last_at_row (n : T.card = 4) (full : Full S T x) (nf : ¬ Fork S T x)
    (h : Four T i j k l) (ij : x+(i-j) ∈ S) (jk : x+(j-k) ∈ S) :
    x+(l-i) ∈ S := by
  obtain ⟨q,hq,ne,lq⟩ := full l h.hd
  rcases h.cases q hq with eq|eq|eq|eq <;> subst q
  · exact lq
  · exact (h.ad.symm (unique_in n nf h.ha h.hb h.ab ij l h.hd h.bd.symm lq)).elim
  · exact (h.bd.symm (unique_in n nf h.hb h.hc h.bc jk l h.hd h.cd.symm lq)).elim
  · exact (ne rfl).elim

/- At the partner of x+i, the outgoing and incoming restrictions use only
   information about x. No assumption is made on other rows of S. -/
private lemma pay_at (n : T.card = 4) (nf : ¬ Fork S T x) (hx : x ∈ S)
    (h : Four T i j k l) (ij : x+(i-j) ∈ S) (jk : x+(j-k) ∈ S)
    (kl : x+(k-l) ∈ S) (li : x+(l-i) ∈ S)
    (gap : x+(i-j)+(k-l) ∉ S) (rev : x+(i-j)+(l-k) ∉ S) :
    ∃ y ∈ S, ∃ p ∈ T, Direct S T y p x := by
  refine ⟨x+(i-j),ij,j,h.hb,i,k,l,h,by abel,?_,?_,gap,rev,jk,kl,li,nf⟩
  · refine ⟨h.ab.symm,by rwa [show x+(i-j)+(j-i)=x by abel],?_⟩
    intro p hp jp edge
    rw [show x+(i-j)+(j-p)=x+(i-p) by abel] at edge
    rcases h.cases p hp with eq|eq|eq|eq <;> subst p
    · rfl
    · exact (jp rfl).elim
    · exact (h.ab (unique_in n nf h.hb h.hc h.bc jk i h.ha h.ac edge)).elim
    · exact (h.ac (unique_in n nf h.hc h.hd h.cd kl i h.ha h.ad edge)).elim
  · intro p hp pi edge
    by_cases pj : p = j
    · exact pj
    rw [show x+(i-j)+(p-i)=x+(p-j) by abel] at edge
    exact (pi (unique_in n nf h.ha h.hb h.ab ij p hp pj edge)).elim

/- If the opposite pair sums to a missing displacement, one of the two
   differences of their displacements must also be missing. -/
private lemma pay_pair (ap : Free S) (n : T.card = 4) (sep : Separate T) (hx : x ∈ S)
    (nf : ¬ Fork S T x) (h : Four T i j k l) (ij : x+(i-j) ∈ S)
    (jk : x+(j-k) ∈ S) (kl : x+(k-l) ∈ S) (li : x+(l-i) ∈ S)
    (gap : x+(i-j)+(k-l) ∉ S) : ∃ y ∈ S, ∃ p ∈ T, Direct S T y p x := by
  by_cases left : x+(i-j)+(l-k) ∈ S
  · refine pay_at n nf hx h.rot.rot kl li ij jk (by rwa [add_right_comm]) ?_
    intro right
    have back := (ap _ left x hx _ right (by abel)).1
    have eq : i-j = k-l := by
      calc
        _ = x+(i-j)+(l-k)-x+(k-l) := by abel
        _ = k-l := by rw [back]; abel
    exact h.ac (sep i h.ha j h.hb k h.hc l h.hd h.ab eq).1
  · exact pay_at n nf hx h ij jk kl li gap left

theorem cycle_pays (ap : Free S) (n : T.card = 4) (sep : Separate T) (hx : x ∈ S)
    (full : Full S T x) (nf : ¬ Fork S T x) : ∃ y ∈ S, ∃ p ∈ T, Direct S T y p x := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨j,hj,ne,ij⟩ := full i hi
  obtain ⟨k,hk,ne',jk⟩ := full j hj
  have ik : i ≠ k := by
    intro e
    subst k
    exact Rows.forbidden ap ij hx (Rows.step_ne x ne) jk (by abel)
  obtain ⟨l,h⟩ := four_extend n hi hj hk ne ik ne'
  have li := last_at_row n full nf h ij jk
  have kl := last_at_row n full nf h.rot.rot.rot li ij
  by_cases left : x+(i-j)+(k-l) ∈ S
  · refine pay_pair ap n sep hx nf h.rot jk kl li ij ?_
    intro right
    have back := (ap _ left x hx _ right (by abel)).1
    have eq : i-j = l-k := by
      calc
        _ = x+(i-j)+(k-l)-x+(l-k) := by abel
        _ = l-k := by rw [back]; abel
    exact h.ad (sep i h.ha j h.hb l h.hd k h.hc h.ab eq).1
  · exact pay_pair ap n sep hx nf h ij jk kl li left

end AbelianFour.Stability
