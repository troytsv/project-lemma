module

public import Lemma029.DiagRows

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Diag

variable {n : ℕ} [NeZero n] {D E : Rel (ZMod n)} {d e : ℝ}
variable {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

variable (C : Base D E d e) (F : Good R r) (H : Good S s) (t : clear E S)

abbrev Maps := graph C F H t ≃g graph C F H t

def side : W n A B → Fin 2
  | .inl _ => 0
  | .inr _ => 1

def iso (p : Equiv.Perm (ZMod n)) (u : Equiv.Perm A) (v : Equiv.Perm B)
    (hp : preserves D p) (hu : preserves R u) (hv : preserves S v) : Maps C F H t where
  toEquiv := Equiv.sumCongr (p.prodCongr u) (p.prodCongr v)
  map_rel_iff' := by
    have he : preserves E p := by
      rcases C.type with rfl|rfl
      · exact hp
      · exact fun _ _ => p.injective.eq_iff
    rintro (⟨i,a⟩|⟨i,b⟩) (⟨j,c⟩|⟨j,k⟩)
    · exact and_congr (hp i j) (hu a c)
    · exact p.injective.eq_iff
    · exact p.injective.eq_iff
    · exact and_congr (he i j) (hv b k)

theorem cross (i j : ZMod n) (a c : A) (b g : B) :
    ∃ f : Maps C F H t, f (.inl (i,a)) = .inl (j,c) ∧ f (.inr (i,b)) = .inr (j,g) := by
  obtain ⟨p,hp,pi⟩ := C.first.trans i j
  obtain ⟨u,hu,ua⟩ := F.trans a c
  obtain ⟨v,hv,vb⟩ := H.trans b g
  exact ⟨iso C F H t p u v hp hu hv,congrArg Sum.inl (Prod.ext pi ua),congrArg Sum.inr (Prod.ext pi vb)⟩

include C in
theorem alt {i j k l : ZMod n} (h : E i j) (g : E k l) :
    ∃ p : Equiv.Perm (ZMod n), preserves D p ∧ p i = k ∧ p j = l := by
  rcases C.type with u|u
  · rw [u] at h g; exact C.first.act h g
  · rw [u] at h g
    subst j; subst l
    obtain ⟨p,hp,pi⟩ := C.first.trans i k
    exact ⟨p,hp,pi,pi⟩

theorem dart {x y u v : W n A B} (h : (graph C F H t).Adj x y)
    (g : (graph C F H t).Adj u v) (a : side x = side u) (b : side y = side v) :
    ∃ f : Maps C F H t, f x = u ∧ f y = v := by
  rcases x with ⟨i,c⟩|⟨i,c⟩ <;> rcases y with ⟨j,f⟩|⟨j,f⟩ <;>
    rcases u with ⟨k,w⟩|⟨k,w⟩ <;> rcases v with ⟨l,z⟩|⟨l,z⟩ <;> simp [side] at a b
  · change D i j ∧ R c f at h
    change D k l ∧ R w z at g
    obtain ⟨p,hp,pi,pj⟩ := C.first.act h.1 g.1
    obtain ⟨q,hq,qc,qf⟩ := F.act h.2 g.2
    exact ⟨iso C F H t p q (Equiv.refl _) hp hq (fun _ _ => Iff.rfl),
      congrArg Sum.inl (Prod.ext pi qc),congrArg Sum.inl (Prod.ext pj qf)⟩
  · change i=j at h; change k=l at g
    subst j; subst l; exact cross C F H t i k c w f z
  · change j=i at h; change l=k at g
    subst j; subst l
    obtain ⟨p,u,v⟩ := cross C F H t i k f z c w
    exact ⟨p,v,u⟩
  · change E i j ∧ S c f at h
    change E k l ∧ S w z at g
    obtain ⟨p,hp,pi,pj⟩ := alt C h.1 g.1
    obtain ⟨q,hq,qc,qf⟩ := H.act h.2 g.2
    exact ⟨iso C F H t p (Equiv.refl _) q hp (fun _ _ => Iff.rfl) hq,
      congrArg Sum.inr (Prod.ext pi qc),congrArg Sum.inr (Prod.ext pj qf)⟩

def distinct (A B : Type) [Fintype A] [Fintype B] (d e r s : ℝ) : Prop :=
  d*r + Fintype.card B ≠ e*s + Fintype.card A

theorem invariant (ne : distinct A B d e r s) (f : Maps C F H t) (x : W n A B) :
    side (f x) = side x := by
  have g := degreeIso _ f x
  have he : (fun _ : W n A B => (1:ℝ)) = lift A B (fun _ => 1) (fun _ => 1) := by
    funext u; cases u <;> rfl
  unfold degree at g; rw [he] at g
  generalize f x = y at g ⊢
  unfold distinct at ne
  rcases x with ⟨i,a⟩|⟨i,b⟩ <;> rcases y with ⟨j,u⟩|⟨j,v⟩
  · rfl
  · rw [lrow,rrow,C.first.reg,C.second.reg] at g
    exact (ne (by linarith)).elim
  · rw [rrow,lrow,C.first.reg,C.second.reg] at g
    exact (ne (by linarith)).elim
  · rfl

open Nut19

include C F H t in
theorem make [Nonempty A] [Nonempty B] (o : Odd n) (bal : balanced A B d e r s)
    (ne : distinct A B d e r s) : ExistsNutOfOrder (n*(Fintype.card A+Fintype.card B)) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨W n A B,inferInstance,?_,graph C F H t,nut C F H t o bal,?_,?_⟩
  · simp [W,Fintype.card_prod,Fintype.card_sum,ZMod.card,mul_add]
  · refine ⟨side,?_,fun x y => ⟨?_,?_⟩⟩
    · intro j; fin_cases j
      · exact ⟨.inl (0,a),rfl⟩
      · exact ⟨.inr (0,b),rfl⟩
    · intro z
      rcases x with ⟨i,c⟩|⟨i,c⟩ <;> rcases y with ⟨j,w⟩|⟨j,w⟩ <;> simp [side] at z
      · obtain ⟨p,h,_⟩ := cross C F H t i j c w b b; exact ⟨p,h⟩
      · obtain ⟨p,_,h⟩ := cross C F H t i j a a c w; exact ⟨p,h⟩
    · rintro ⟨p,rfl⟩; exact (invariant C F H t ne p x).symm
  · refine Split.edges _ side (fun {x y u v} => dart C F H t) (invariant C F H t ne) ?_
    obtain ⟨c,ac⟩ := F.neighbor a
    obtain ⟨w,bw⟩ := H.neighbor b
    obtain ⟨j,h⟩ := C.second.neighbor 0
    intro z; fin_cases z
    · exact ⟨.inl (0,a),.inl (0+1,c),⟨C.step 0,ac⟩,rfl⟩
    · exact ⟨.inl (0,a),.inr (0,b),rfl,rfl⟩
    · exact ⟨.inr (0,b),.inr (j,w),⟨h,bw⟩,rfl⟩

end Diag

end NutInc
