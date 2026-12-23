module

public import Lemma028.Targets

@[expose] public section

namespace Balanced28
open Finset Reflection019

variable {A : Finset ℤ} {a b u v c d : ℤ}

/-- The scale is signed. All six labels are literal members of the input set. -/
def Shape (A : Finset ℤ) : Prop :=
  ∃ z t x y : ℤ, t ≠ 0 ∧
    (A = {z,z+t,x,x+t,y,y+2*t} ∨
     A = {z,z+t,z+3*t,x,x+t,y} ∨
     A = {z,z+t,z+3*t,z+4*t,x,y})

private theorem Fork.swap (h : Fork A a b u v c d) : Fork A u v a b c d :=
  ⟨h.hu,h.hv,h.ha,h.hb,h.hc,h.hd,h.cd,h.au.symm,h.second,h.first⟩

private theorem Fork.rev (h : Fork A a b u v c d) : Fork A b a v u d c := by
  have h1 := h.first
  have h2 := h.second
  have h3 := h.au
  exact ⟨h.hb,h.ha,h.hv,h.hu,h.hd,h.hc,h.cd.symm,by omega,h1.symm,h2.symm⟩

private theorem apart (hf : ProgressionFree A) (h : Fork A a b u v c d) :
    a ≠ v ∧ b ≠ u ∧ a ≠ c ∧ b ≠ d := by
  obtain ⟨ha,hb,hu,hv,hc,hd,hcd,hau,h1,h2⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    exact hau (hf _ hu _ ha _ hb (by omega)).symm
  · intro e
    have h' := hf _ ha _ hb _ hv (by omega)
    omega
  · intro e
    have h' := hf _ ha _ hb _ hd (by omega)
    omega
  · intro e
    have h' := hf _ hc _ ha _ hb (by omega)
    omega

private theorem touch (n : A.card = 6) (hf : ProgressionFree A)
    (h : Fork A a b u v c d) (bc : b = c) : Shape A := by
  obtain ⟨av,bu,_,_⟩ := apart hf h
  have vd := (apart hf h.swap).2.2.2
  obtain ⟨ha,hb,hu,hv,_,hd,cd,au,e,f⟩ := h
  have ab : a ≠ b := by omega
  have ad : a ≠ d := by omega
  have bd : b ≠ d := by omega
  have bv : b ≠ v := by omega
  have dv := Ne.symm vd
  have uv : u ≠ v := by omega
  have hb' : a+(b-a) = b := by omega
  have hd' : a+3*(b-a) = d := by omega
  by_cases ud : u = d
  · have sub : ({a,b,d,v} : Finset ℤ) ⊆ A :=
      insert_subset ha (insert_subset hb (insert_subset hd (singleton_subset_iff.mpr hv)))
    have count : (A \ {a,b,d,v}).card = 2 := by
      rw [card_sdiff_of_subset sub,n]
      simp [card_insert_of_notMem,ab,ad,av,bd,bv,dv]
    obtain ⟨x,y,_,s⟩ := card_eq_two.mp count
    have fill := sdiff_union_of_subset sub
    rw [s] at fill
    refine ⟨a,b-a,x,y,by omega,Or.inr (Or.inr ?_)⟩
    rw [hb',hd',show a+4*(b-a)=v by omega,← fill]
    ext z
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  · have sub : ({a,b,d,u,v} : Finset ℤ) ⊆ A :=
      insert_subset ha (insert_subset hb (insert_subset hd (insert_subset hu
        (singleton_subset_iff.mpr hv))))
    have count : (A \ {a,b,d,u,v}).card = 1 := by
      rw [card_sdiff_of_subset sub,n]
      simp [card_insert_of_notMem,ab,ad,au,av,bd,bu,bv,Ne.symm ud,dv,uv]
    obtain ⟨y,s⟩ := card_eq_one.mp count
    have fill := sdiff_union_of_subset sub
    rw [s] at fill
    refine ⟨a,b-a,u,y,by omega,Or.inr (Or.inl ?_)⟩
    rw [hb',hd',show u+(b-a)=v by omega,← fill]
    ext z
    simp only [mem_insert,mem_singleton,mem_union]
    tauto

/-- The two unit pairs are disjoint. After orienting a contact as b=c,
the only possible further contact is u=d. -/
theorem forms (n : A.card = 6) (hf : ProgressionFree A)
    (h : Fork A a b u v c d) : Shape A := by
  by_cases bc : b = c
  · exact touch n hf h bc
  by_cases ad : a = d
  · exact touch n hf h.rev ad
  by_cases vc : v = c
  · exact touch n hf h.swap vc
  by_cases ud : u = d
  · exact touch n hf h.swap.rev ud
  obtain ⟨av,bu,ac,bd⟩ := apart hf h
  obtain ⟨_,_,uc,vd⟩ := apart hf h.swap
  obtain ⟨ha,hb,hu,hv,hc,hd,cd,au,e,f⟩ := h
  have ab : a ≠ b := by omega
  have bv : b ≠ v := by omega
  have uv : u ≠ v := by omega
  have count : ({a,b,u,v,c,d} : Finset ℤ).card = 6 := by
    simp [card_insert_of_notMem,ab,au,av,ac,ad,bu,bv,bc,bd,uv,uc,ud,vc,vd,cd]
  refine ⟨a,b-a,u,c,by omega,Or.inl ?_⟩
  rw [show a+(b-a)=b by omega,show u+(b-a)=v by omega,show c+2*(b-a)=d by omega]
  symm
  exact eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (insert_subset hu
    (insert_subset hv (insert_subset hc (singleton_subset_iff.mpr hd)))))) (by rw [n,count])

#print axioms forms
end Balanced28
