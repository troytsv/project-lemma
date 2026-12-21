import Layout

noncomputable section
open Classical
namespace NutInc.Scheme

/- A relabelled version of the orbital construction in Rozman and Šparl,
   journal Construction 6 (arXiv Construction 3.3). The two loop exclusions
   in the paper follow here from requiring the represented graph to be simple. -/

variable {X : Type}

def transitive (P : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ x y : X, ∃ g ∈ P, g x = y

def orbital (P : Subgroup (Equiv.Perm X)) (D : Rel X) : Prop :=
  ∃ x y : X, ∀ u v, D u v ↔ ∃ g ∈ P, g x = u ∧ g y = v

def paired (P : Subgroup (Equiv.Perm X)) (D : Rel X) : Prop :=
  orbital P D ∧ ∀ i j, D i j → D j i

theorem orbital.invariant {P : Subgroup (Equiv.Perm X)} {D : Rel X}
    (h : orbital P D) {g : Equiv.Perm X} (hg : g ∈ P) : preserves D g := by
  obtain ⟨x,y,d⟩ := h
  intro i j
  rw [d,d]
  constructor
  · rintro ⟨f,hf,hx,hy⟩
    exact ⟨g⁻¹*f,P.mul_mem (P.inv_mem hg) hf,by simp [hx],by simp [hy]⟩
  · rintro ⟨f,hf,hx,hy⟩
    exact ⟨g*f,P.mul_mem hg hf,by simp [hx],by simp [hy]⟩

theorem paired.masked {P : Subgroup (Equiv.Perm X)} {D : Rel X}
    (h : paired P D) : mask D := by
  refine ⟨h.2,?_⟩
  obtain ⟨x,y,d⟩ := h.1
  by_cases e : x=y
  · subst y
    right
    intro i j hij
    obtain ⟨f,_,hi,hj⟩ := (d i j).mp hij
    exact hi.symm.trans hj
  · left
    intro i hii
    obtain ⟨f,_,hi,hj⟩ := (d i i).mp hii
    exact e (f.injective (hi.trans hj.symm))

abbrev Place (k m t : ℕ) := Fin k × (Fin m ⊕ Fin t)

variable {k m t : ℕ}

def relation (D E C : Rel (Fin k)) (R : Rel (Fin m)) (S : Rel (Fin t)) :
    Rel (Place k m t)
  | (i,.inl a), (j,.inl b) => D i j ∧ R a b
  | (i,.inr a), (j,.inr b) => E i j ∧ S a b
  | (i,.inl _), (j,.inr _) => C i j
  | (i,.inr _), (j,.inl _) => C j i

structure Data (k m t : ℕ) where
  large : 1 < k
  labelsL : 0 < m
  labelsR : 0 < t
  P : Subgroup (Equiv.Perm (Fin k))
  Q : Subgroup (Equiv.Perm (Fin m))
  T : Subgroup (Equiv.Perm (Fin t))
  p : transitive P
  q : transitive Q
  u : transitive T
  D : Rel (Fin k)
  E : Rel (Fin k)
  C : Rel (Fin k)
  R : Rel (Fin m)
  S : Rel (Fin t)
  d : paired P D
  e : paired P E
  c : orbital P C
  r : paired Q R
  s : paired T S

def Presents {W : Type} (G : SimpleGraph W) :=
  ∃ (k m t : ℕ) (a : Data k m t) (z : W ≃ Place k m t),
    ∀ x y, G.Adj x y ↔ relation a.D a.E a.C a.R a.S (z x) (z y)

variable {W : Type} (G : SimpleGraph W) (a : Data k m t)
    (z : W ≃ Place k m t)
    (adj : ∀ x y, G.Adj x y ↔ relation a.D a.E a.C a.R a.S (z x) (z y))

include adj in
theorem acts (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin m)) (u : Equiv.Perm (Fin t))
    (hp : p ∈ a.P) (hq : q ∈ a.Q) (hu : u ∈ a.T) :
    ∃ f : G ≃g G, ∀ x, z (f x) = (p.prodCongr (q.sumCongr u)) (z x) := by
  let v := p.prodCongr (q.sumCongr u)
  have ok : ∀ x y, relation a.D a.E a.C a.R a.S (v x) (v y) ↔
      relation a.D a.E a.C a.R a.S x y := by
    rintro ⟨i,b|b⟩ ⟨j,d|d⟩
    · exact and_congr (a.d.1.invariant hp i j) (a.r.1.invariant hq b d)
    · exact a.c.invariant hp i j
    · exact a.c.invariant hp j i
    · exact and_congr (a.e.1.invariant hp i j) (a.s.1.invariant hu b d)
  let f := z.trans (v.trans z.symm)
  have zz (x : W) : z (f x) = v (z x) := z.apply_symm_apply _
  refine ⟨⟨f,?_⟩,zz⟩
  intro x y
  rw [adj,adj,zz,zz]
  exact ok _ _

def l (z : W ≃ Place k m t) (u : Fin k × Fin m) := z.symm (u.1,.inl u.2)
def r (z : W ≃ Place k m t) (u : Fin k × Fin t) := z.symm (u.1,.inr u.2)

include adj in
theorem sameL (x y : Fin k × Fin m) : ∃ f : G ≃g G, f (l z x) = l z y := by
  obtain ⟨p,hp,h⟩ := a.p x.1 y.1
  obtain ⟨q,hq,j⟩ := a.q x.2 y.2
  obtain ⟨f,hf⟩ := acts G a z adj p q 1 hp hq a.T.one_mem
  refine ⟨f,z.injective ?_⟩
  rw [hf]
  simp [l,h,j]

include adj in
theorem sameR (x y : Fin k × Fin t) : ∃ f : G ≃g G, f (r z x) = r z y := by
  obtain ⟨p,hp,h⟩ := a.p x.1 y.1
  obtain ⟨u,hu,j⟩ := a.u x.2 y.2
  obtain ⟨f,hf⟩ := acts G a z adj p 1 u hp a.Q.one_mem hu
  refine ⟨f,z.injective ?_⟩
  rw [hf]
  simp [r,h,j]

include adj in
theorem grid : CommonGrid G := by
  refine ⟨k,Fin m ⊕ Fin t,inferInstance,z,?_,?_⟩
  · intro x y h
    obtain ⟨p,hp,v⟩ := a.p (z x).1 (z y).1
    obtain ⟨f,hf⟩ := acts G a z adj p 1 1 hp a.Q.one_mem a.T.one_mem
    refine ⟨f,z.injective ?_⟩
    rw [hf]
    exact Prod.ext v (by change (Equiv.sumCongr (1 : Equiv.Perm (Fin m))
      (1 : Equiv.Perm (Fin t))) (z x).2 = (z y).2; rw [h]; cases (z y).2 <;> rfl)
  · intro u x y h hx hy
    obtain ⟨⟨i,b|b⟩,rfl⟩ := z.symm.surjective u <;>
      obtain ⟨⟨j,c|c⟩,rfl⟩ := z.symm.surjective x <;>
      obtain ⟨⟨o,d|d⟩,rfl⟩ := z.symm.surjective y <;>
      simp only [z.apply_symm_apply] at h <;> subst o
    all_goals first
      | exact (hx (sameL G a z adj (i,b) (j,c))).elim
      | exact (hy (sameL G a z adj (i,b) (j,d))).elim
      | exact (hx (sameR G a z adj (i,b) (j,c))).elim
      | exact (hy (sameR G a z adj (i,b) (j,d))).elim
      | simp only [adj,z.apply_symm_apply,relation]

end NutInc.Scheme
