module

public import Deletion019.PathTypes

@[expose] public section

namespace Score27Path
open Finset Modular019
variable {K : Type*} [CommRing K] [DecidableEq K]
variable {A : Finset K} {r s a b c d u v : K}

private theorem fill_same {i : Bool} (hA : A.card = 6) (hf : ProgressionFree A)
    (h : Match A i r a b c d) (k : Match A i s a b u v)
    (hcu : c ≠ u) (hlen : d-c = v-u) :
    A = {a,b,c,d,u,v} := by
  have hcv : c ≠ v := by
    intro he
    have he' : c+c = d+u := by rw [← he] at hlen; linear_combination -hlen
    exact h.cd (hf _ h.hd _ h.hc _ k.hc (by rw [← he']; ring)).symm
  have hdu : d ≠ u := by
    intro he
    have he' : c+v = d+d := by rw [← he] at hlen; linear_combination -hlen
    exact h.cd (hf _ h.hc _ h.hd _ k.hd (by rw [he']; ring))
  have hdv : d ≠ v := by
    intro he
    apply hcu
    rw [← he] at hlen
    linear_combination -hlen
  have n : ({a,b,c,d,u,v} : Finset K).card = 6 := by
    simp [card_insert_of_notMem,h.ab,h.ac,h.ad,k.ac,k.ad,h.bc,h.bd,k.bc,k.bd,
      h.cd,hcu,hcv,hdu,hdv,k.cd]
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset h.ha (insert_subset h.hb (insert_subset h.hc (insert_subset h.hd
      (insert_subset k.hc (singleton_subset_iff.mpr k.hd)))))
  · rw [hA,n]

theorem short_middle (hA : A.card = 6) (hf : ProgressionFree A) (hne : r ≠ s)
    (h : Match A true r a b c d) (k : Match A true s a b u v) :
    FormB A := by
  have e : 2*a-c=r ∧ 2*b-d=r := h.eqs
  have f : 2*a-u=s ∧ 2*b-v=s := k.eqs
  have hcu : c ≠ u := fun he => hne (e.1.symm.trans ((congrArg (fun z => 2*a-z) he).trans f.1))
  have g : c+2*(b-a) = d := by linear_combination e.2 - e.1
  have j : u+2*(b-a) = v := by linear_combination f.2 - f.1
  have he := fill_same hA hf h k hcu (by linear_combination j - g)
  refine ⟨a,b-a,c,u,sub_ne_zero.mpr h.ab.symm,?_⟩
  rwa [g,j,add_sub_cancel]

theorem long_middle [IsDomain K] (h2 : (2 : K) ≠ 0)
    (hA : A.card = 6) (hf : ProgressionFree A) (hne : r ≠ s)
    (h : Match A false r a b c d) (k : Match A false s a b u v) :
    FormA A := by
  have e : 2*c-a=r ∧ 2*d-b=r := h.eqs
  have f : 2*u-a=s ∧ 2*v-b=s := k.eqs
  have hcu : c ≠ u := fun he => hne (e.1.symm.trans ((congrArg (fun z => 2*z-a) he).trans f.1))
  have g : a+2*(d-c) = b := by linear_combination e.2 - e.1
  have j : a+2*(v-u) = b := by linear_combination f.2 - f.1
  have hl : d-c = v-u := mul_left_cancel₀ h2 (add_left_cancel (g.trans j.symm))
  have hv : u+(d-c) = v := by rw [hl]; ring
  have he := fill_same hA hf h k hcu hl
  refine ⟨c,d-c,u,a,sub_ne_zero.mpr h.cd.symm,?_⟩
  rw [he,hv,g,show c+(d-c)=d by ring]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

#print axioms short_middle
#print axioms long_middle
end Score27Path
