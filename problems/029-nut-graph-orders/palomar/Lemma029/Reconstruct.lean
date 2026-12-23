module

public import Lemma029.Rigidity

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Rigid

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}


omit [Fintype B] in
theorem fibre {I : Type} (u : I × A → I × A) (hu : Function.Injective u)
    (p : Equiv.Perm I) (first : ∀ i a, (u (i,a)).1 = p i) :
    ∃ v : I → Equiv.Perm A, ∀ i a, u (i,a) = (p i,v i a) := by
  have h (i : I) : Function.Injective (fun a => (u (i,a)).2) := by
    intro a b e
    have : u (i,a) = u (i,b) := Prod.ext ((first i a).trans (first i b).symm) e
    exact congrArg Prod.snd (hu this)
  exact ⟨fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (h i)),
    fun i a => Prod.ext (first i a) rfl⟩

omit [Fintype A] [Fintype B] in
theorem recover [Nonempty A] [Nonempty B] (hn : 5 ≤ n)
    (u : Fin n × A → Fin n × A) (v : Pair n × B → Pair n × B)
    (flag : ∀ i a e b, (u (i,a)).1 ∈ (v (e,b)).1.val ↔ i ∈ e.val) :
    ∃ p : Equiv.Perm (Fin n), (∀ i a, (u (i,a)).1 = p i) ∧ (∀ e b, (v (e,b)).1 = pairPerm p e) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  let w (i : Fin n) := (u (i,a)).1
  have z : Function.Injective w := by
    intro i j eq
    apply separate hn
    intro e
    rw [← flag i a e b,← flag j a e b,show (u (i,a)).1 = (u (j,a)).1 from eq]
  let p := Equiv.ofBijective w (Finite.injective_iff_bijective.mp z)
  have E (e : Pair n) (t : B) : (v (e,t)).1 = pairPerm p e := by
    apply Subtype.ext
    ext i
    obtain ⟨j,rfl⟩ := p.surjective i
    rw [pairMem]
    exact flag j a e t
  refine ⟨p,?_,E⟩
  intro i c
  obtain ⟨j,eq⟩ := p.surjective (u (i,c)).1
  rw [← eq]
  apply congrArg p
  apply separate hn
  intro e
  rw [← pairMem p e j,eq,← E e b,flag]

theorem form [Nonempty A] [Nonempty B] (d : Rule) (hn : 5 ≤ n) (F : Good R r) (H : Good S s)
    (keep : ∀ f : Aut d n F H, ∀ x, color (f x) = color x) (f : Aut d n F H) :
    ∃ (p : Equiv.Perm (Fin n)) (u : Fin n → Equiv.Perm A) (v : Pair n → Equiv.Perm B),
      (∀ i a, f (.inl (i,a)) = .inl (p i,u i a)) ∧
      (∀ e b, f (.inr (e,b)) = .inr (pairPerm p e,v e b)) := by
  have h (x : Fin n × A) : ∃ y, f (.inl x) = .inl y := by
    have h := keep f (.inl x)
    cases e : f (.inl x) with
    | inl y => exact ⟨y,rfl⟩
    | inr y => simp [e,color] at h
  have k (x : Pair n × B) : ∃ y, f (.inr x) = .inr y := by
    have h := keep f (.inr x)
    cases e : f (.inr x) with
    | inr y => exact ⟨y,rfl⟩
    | inl y => simp [e,color] at h
  choose g hg using h
  choose l hl using k
  have ig : Function.Injective g := by
    intro x y e
    apply Sum.inl.inj (β:=Pair n × B)
    apply f.injective; rw [hg,hg,e]
  have il : Function.Injective l := by
    intro x y e
    apply Sum.inr.inj (α:=Fin n × A)
    apply f.injective; rw [hl,hl,e]
  have flag (i a e b) : (g (i,a)).1 ∈ (l (e,b)).1.val ↔ i ∈ e.val := by
    have t := f.map_rel_iff (a:=.inl (i,a)) (b:=.inr (e,b))
    rw [hg,hl] at t
    exact t
  obtain ⟨p,t,h'⟩ := recover hn g l flag
  obtain ⟨u,hu⟩ := fibre g ig p t
  obtain ⟨v,hv⟩ := fibre l il _ h'
  exact ⟨p,u,v,fun i a => by rw [hg,hu],fun e b => by rw [hl,hv]⟩

/-- Even when the labels are disconnected the cross-incidence and
    internal relations force a unique global permutation on each factor. -/
theorem fullIf [Nonempty A] [Nonempty B] (d : Rule) (hn : 5 ≤ n) (F : Good R r) (H : Good S s)
    (keep : ∀ f : Aut d n F H, ∀ x, color (f x) = color x) (f : Aut d n F H) :
    ∃! z : Equiv.Perm (Fin n) × {u : Equiv.Perm A // preserves R u} ×
        {v : Equiv.Perm B // preserves S v},
      ∀ x, f x = iso d F H z.1 z.2.1.val z.2.2.val z.2.1.property z.2.2.property x := by
  obtain ⟨p,u,v,left,right⟩ := form d hn F H keep f
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  let t := edge i j ij
  have L (k l : Fin n) (h : k ≠ l) (a b : A) : R (u k a) (u l b) ↔ R a b := by
    have e := f.map_rel_iff (a:=.inl (k,a)) (b:=.inl (l,b))
    rw [left,left] at e
    change (p k ≠ p l ∧ R (u k a) (u l b)) ↔ (k ≠ l ∧ R a b) at e
    simpa only [and_iff_right h,and_iff_right (p.injective.ne h)] using e
  have T (k l : Pair n) (h : d.link k l) (a b : B) : S (v k a) (v l b) ↔ S a b := by
    have e := f.map_rel_iff (a:=.inr (k,a)) (b:=.inr (l,b))
    rw [right,right] at e
    change (d.link (pairPerm p k) (pairPerm p l) ∧ S (v k a) (v l b)) ↔ (d.link k l ∧ S a b) at e
    simpa only [and_iff_right h,and_iff_right ((d.maps p k l).mpr h)] using e
  have E (l : Fin n) : u l = u i := by
    obtain ⟨k,a,b⟩ := third hn l i
    exact neighborEq F.inj (u k) _ _ (L k l a) (L k i b)
  have D (l : Pair n) : v l = v t := by
    apply viaTouch (f:=v) _ l t
    intro x y h
    obtain ⟨k,a,b⟩ := commonNext d hn h
    exact neighborEq H.inj (v k) _ _ (T k x a) (T k y b)
  have U : preserves R (u i) := by
    have e := L i j ij
    rw [E j] at e
    exact e
  have W : preserves S (v t) := by
    obtain ⟨l,h⟩ := (d.good hn).neighbor t
    have e := T t l h
    rw [D l] at e
    exact e
  refine ⟨⟨p,⟨u i,U⟩,⟨v t,W⟩⟩,?_,?_⟩
  · rintro (⟨k,a⟩ | ⟨l,b⟩)
    · rw [left,E]; rfl
    · rw [right,D]; rfl
  rintro ⟨q,⟨g,hg⟩,⟨l,hl⟩⟩ w
  have a (k : Fin n) (c : A) : (p k,u k c) = (q k,g c) :=
    Sum.inl.inj ((left k c).symm.trans (w (.inl (k,c))))
  have b (c : B) : (pairPerm p t,v t c) = (pairPerm q t,l c) :=
    Sum.inr.inj ((right t c).symm.trans (w (.inr (t,c))))
  obtain ⟨c⟩ := ‹Nonempty A›
  refine Prod.ext (Equiv.ext ?_) (Prod.ext (Subtype.ext (Equiv.ext ?_)) (Subtype.ext (Equiv.ext ?_)))
  · exact fun k => (congrArg Prod.fst (a k c)).symm
  · exact fun x => (congrArg Prod.snd (a i x)).symm
  · exact fun x => (congrArg Prod.snd (b x)).symm

theorem full [Nonempty A] [Nonempty B] (d : Rule) (hn : 5 ≤ n) (F : Good R r) (H : Good S s)
    (ne : distinct d A B n r s) (f : Aut d n F H) :
    ∃! z : Equiv.Perm (Fin n) × {u : Equiv.Perm A // preserves R u} ×
        {v : Equiv.Perm B // preserves S v},
      ∀ x, f x = iso d F H z.1 z.2.1.val z.2.2.val z.2.1.property z.2.2.property x :=
  fullIf d hn F H (invariant d hn F H ne) f

end Rigid

end NutInc
