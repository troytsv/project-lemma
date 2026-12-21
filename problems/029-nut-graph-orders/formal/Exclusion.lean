import OrbitalPresentation
import Conclusion

noncomputable section
open Classical
namespace NutInc.Scheme

variable {W U V : Type} [Fintype W] (G : SimpleGraph W)
    {k m : ℕ} (D : Rel (Fin k)) (R : Rel (Fin m))

/- Either displayed half, viewed through an arbitrary injective numbering
   of an entire vertex orbit, is itself a tensor product. -/
private theorem fromSide
    (c : W → Fin 2) (surj : Function.Surjective c)
    (orbits : ∀ x y, c x = c y ↔ ∃ g : G ≃g G, g x = y)
    (L : Fin k × Fin m → W) (R' : V → W)
    (both : ∀ w, (∃ x, L x = w) ∨ ∃ y, R' y = w)
    (left : ∀ x y, ∃ g : G ≃g G, g (L x) = L y)
    (right : ∀ x y, ∃ g : G ≃g G, g (R' x) = R' y)
    (inj : Function.Injective L)
    (big : 1 < k) (dvd : k ∣ Fintype.card W) (d : mask D) (r : mask R)
    (adj : ∀ x y, G.Adj (L x) (L y) ↔ times D R x y)
    (f : U → W) (u : U) (hf : Function.Injective f)
    (all : ∀ w, (∃ g : G ≃g G, g (f u) = w) ↔ ∃ i, f i = w)
    (p : Fin k × Fin m) (hp : L p = f u) :
    tensorAt (Fintype.card W) (fun i j => G.Adj (f i) (f j)) := by
  have same (x) : c (f u) = c (L x) := hp ▸ (orbits _ _).mpr (left p x)
  have diff (y) : c (f u) ≠ c (R' y) := by
    intro he
    have const (w) : c (f u) = c w := by
      rcases both w with ⟨x,rfl⟩|⟨z,rfl⟩
      · exact same x
      · exact he.trans ((orbits _ _).mpr (right y z))
    obtain ⟨i,hi⟩ := surj 0
    obtain ⟨j,hj⟩ := surj 1
    exact (by decide : (0 : Fin 2) ≠ 1) (hi.symm.trans
      (((const i).symm.trans (const j)).trans hj))
  choose g hg using (fun x => (all _).mp ((orbits _ _).mp (same x)))
  have bij : Function.Bijective g := by
    constructor
    · intro i j h
      exact inj ((hg i).symm.trans ((congrArg f h).trans (hg j)))
    · intro i
      rcases both (f i) with ⟨x,hx⟩ | ⟨y,hy⟩
      · exact ⟨x,hf ((hg x).trans hx)⟩
      · exact (diff y (((orbits _ _).mpr ((all _).mpr ⟨i,rfl⟩)).trans
          (congrArg c hy.symm))).elim
  let e := Equiv.ofBijective g bij
  refine ⟨k,m,e.symm,D,R,big,dvd,d,r,?_⟩
  intro i j
  have fix (x) : f x = L (e.symm x) := by
    refine Eq.trans ?_ (hg (e.symm x))
    exact congrArg f (e.apply_symm_apply x).symm
  change G.Adj (f i) (f j) ↔ _
  rw [fix i,fix j]
  exact adj _ _

theorem necessary (h : Nut19.HasVertexOrbits G 2) (present : Presents G) : ProductLayout G := by
  obtain ⟨k,m,t,a,z,H⟩ := present
  refine ⟨grid G a z H,?_⟩
  intro U _ f u hf hall
  obtain ⟨c,hc,ho⟩ := h
  have both (w) : (∃ x, l z x = w) ∨ ∃ y, r z y = w := by
    obtain ⟨⟨i,b|b⟩,rfl⟩ := z.symm.surjective w
    · exact .inl ⟨(i,b),rfl⟩
    · exact .inr ⟨(i,b),rfl⟩
  have dvd : k ∣ Fintype.card W := by
    rw [Fintype.card_congr z]
    unfold Place
    rw [Fintype.card_prod, Fintype.card_fin]
    exact dvd_mul_right _ _
  rcases both (f u) with ⟨x,hx⟩ | ⟨x,hx⟩
  · refine fromSide G a.D a.R c hc ho (l z) (r z) both
      (sameL G a z H) (sameR G a z H) ?_ a.large dvd a.d.masked a.r.masked
      ?_ f u hf hall x hx
    · rintro ⟨i,b⟩ ⟨j,d⟩
      simp [l]
    · rintro ⟨i,b⟩ ⟨j,d⟩
      simp [H,l,relation,times]
  · refine fromSide G a.E a.S c hc ho (r z) (l z) (fun w => (both w).symm)
      (sameR G a z H) (sameL G a z H) ?_ a.large dvd a.e.masked a.s.masked
      ?_ f u hf hall x hx
    · rintro ⟨i,b⟩ ⟨j,d⟩
      simp [r]
    · rintro ⟨i,b⟩ ⟨j,d⟩
      simp [H,r,relation,times]

theorem notOrbital29 : ∀ n ∈ outside29,
    ∃ (X : Type) (fin : Fintype X), @Fintype.card X fin = n ∧
    ∃ G : SimpleGraph X, @Nut19.IsNut X fin G ∧ Nut19.HasVertexOrbits G 2 ∧
      Nut19.HasEdgeOrbits G 3 ∧ ¬ Presents G := by
  intro n hn
  obtain ⟨X,f,a,G,k,v,e,r⟩ := different29 n hn
  exact ⟨X,f,a,G,k,v,e,fun p => r (necessary G v p)⟩

theorem target : ¬ Presents Target.G := by
  rintro ⟨k,m,t,a,z,H⟩
  exact Target.correct.2.2.2.2 (grid _ a z H)

end NutInc.Scheme
