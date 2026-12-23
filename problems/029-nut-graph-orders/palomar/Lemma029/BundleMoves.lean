module

public import Lemma029.BundleKernel

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Bundle

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
variable {R : Rel (I × A)} {S : Rel B} {r s : ℝ}

variable (C : Blocks R r) (H : Good S s) (t : ∀ b, ¬S b b)

abbrev Maps := graph C H t ≃g graph C H t

def side : W I A B → Fin 2
  | .inl _ => 0
  | .inr _ => 1

def iso (f : Equiv.Perm (I × A)) (p : Equiv.Perm I) (v : Equiv.Perm B)
    (hf : preserves R f) (hp : lifts f p) (hv : preserves S v) : Maps C H t where
  toEquiv := Equiv.sumCongr f (p.prodCongr v)
  map_rel_iff' := by
    rintro (⟨i,a⟩|⟨i,b⟩) (⟨j,c⟩|⟨j,k⟩)
    · exact hf _ _
    · change (f (i,a)).1 = p j ↔ i=j
      rw [hp]; exact p.injective.eq_iff
    · change (f (j,c)).1 = p i ↔ j=i
      rw [hp]; exact p.injective.eq_iff
    · exact and_congr p.injective.eq_iff (hv b k)

theorem cross (i j : I) (a c : A) (b g : B) :
    ∃ f : Maps C H t, f (.inl (i,a)) = .inl (j,c) ∧ f (.inr (i,b)) = .inr (j,g) := by
  obtain ⟨x,hx⟩ := C.good.neighbor (i,a)
  obtain ⟨y,hy⟩ := C.good.neighbor (j,c)
  obtain ⟨u,p,hu,hp,eq,_⟩ := C.across hx hy
  obtain ⟨v,hv,vb⟩ := H.trans b g
  have pi : p i = j := (hp (i,a)).symm.trans (congrArg Prod.fst eq)
  exact ⟨iso C H t u p v hu hp hv,congrArg Sum.inl eq,congrArg Sum.inr (Prod.ext pi vb)⟩

theorem dart [Nonempty A] {x y u v : W I A B} (h : (graph C H t).Adj x y)
    (g : (graph C H t).Adj u v) (a : side x = side u) (b : side y = side v) :
    ∃ f : Maps C H t, f x = u ∧ f y = v := by
  rcases x with ⟨i,c⟩|⟨i,c⟩ <;> rcases y with ⟨j,f⟩|⟨j,f⟩ <;>
    rcases u with ⟨k,w⟩|⟨k,w⟩ <;> rcases v with ⟨l,z⟩|⟨l,z⟩ <;> simp [side] at a b
  · obtain ⟨q,p,hq,hp,e,r'⟩ := C.across h g
    exact ⟨iso C H t q p (Equiv.refl _) hq hp (fun _ _ => Iff.rfl),
      congrArg Sum.inl e,congrArg Sum.inl r'⟩
  · change i=j at h; change k=l at g
    subst j; subst l; exact cross C H t i k c w f z
  · change j=i at h; change l=k at g
    subst j; subst l
    obtain ⟨p,u,v⟩ := cross C H t i k f z c w
    exact ⟨p,v,u⟩
  · change i=j ∧ S c f at h; change k=l ∧ S w z at g
    obtain ⟨rfl,h⟩ := h
    obtain ⟨rfl,g⟩ := g
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨x,hx⟩ := C.good.neighbor (i,a)
    obtain ⟨y,hy⟩ := C.good.neighbor (k,a)
    obtain ⟨u,p,hu,hp,eq,_⟩ := C.across hx hy
    have pi : p i = k := (hp (i,a)).symm.trans (congrArg Prod.fst eq)
    obtain ⟨q,hq,qc,qf⟩ := H.act h g
    exact ⟨iso C H t u p q hu hp hq,congrArg Sum.inr (Prod.ext pi qc),
      congrArg Sum.inr (Prod.ext pi qf)⟩

def distinct (A B : Type) [Fintype A] [Fintype B] (r s : ℝ) : Prop :=
  r + Fintype.card B ≠ s + Fintype.card A

theorem invariant (ne : distinct A B r s) (f : Maps C H t) (x : W I A B) :
    side (f x) = side x := by
  have g := degreeIso _ f x
  have he : (fun _ : W I A B => (1:ℝ)) = profile I A B 1 1 := by
    funext u; cases u <;> rfl
  unfold degree at g; rw [he] at g
  generalize f x = y at g ⊢
  unfold distinct at ne
  rcases x with ⟨i,a⟩|⟨i,b⟩ <;> rcases y with ⟨j,u⟩|⟨j,v⟩
  · rfl
  · rw [rowL,rowR] at g; exact (ne (by linarith)).elim
  · rw [rowR,rowL] at g; exact (ne (by linarith)).elim
  · rfl

open Nut19

include C H t in
theorem complete [Nonempty I] [Nonempty A] [Nonempty B] (bal : balance A B r s)
    (ne : distinct A B r s) :
    IsNut (graph C H t) ∧ HasVertexOrbits (graph C H t) 2 ∧ HasEdgeOrbits (graph C H t) 3 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨nut C H t bal,?_,?_⟩
  · refine ⟨side,?_,fun x y => ⟨?_,?_⟩⟩
    · intro j; fin_cases j
      · exact ⟨.inl (i,a),rfl⟩
      · exact ⟨.inr (i,b),rfl⟩
    · intro z
      rcases x with ⟨j,c⟩|⟨j,c⟩ <;> rcases y with ⟨k,w⟩|⟨k,w⟩ <;> simp [side] at z
      · obtain ⟨p,h,_⟩ := cross C H t j k c w b b; exact ⟨p,h⟩
      · obtain ⟨p,_,h⟩ := cross C H t j k a a c w; exact ⟨p,h⟩
    · rintro ⟨p,rfl⟩; exact (invariant C H t ne p x).symm
  · refine Split.edges _ side (fun {x y u v} => dart C H t) (invariant C H t ne) ?_
    obtain ⟨c,ac⟩ := C.good.neighbor (i,a)
    obtain ⟨w,bw⟩ := H.neighbor b
    intro z; fin_cases z
    · exact ⟨.inl (i,a),.inl c,ac,rfl⟩
    · exact ⟨.inl (i,a),.inr (i,b),rfl,rfl⟩
    · exact ⟨.inr (i,b),.inr (i,w),⟨rfl,bw⟩,rfl⟩
include C H t in
theorem make [Nonempty I] [Nonempty A] [Nonempty B] (bal : balance A B r s)
    (ne : distinct A B r s) :
    ExistsNutOfOrder (Fintype.card I*(Fintype.card A+Fintype.card B)) := by
  refine ⟨W I A B,inferInstance,?_,graph C H t,complete C H t bal ne⟩
  simp [W,Fintype.card_prod,Fintype.card_sum,mul_add]

end Bundle

end NutInc
