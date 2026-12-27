import Spokes
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
def only (a r w : Nat) (P : Board) := ∀ x, x≤r → pair a r P x → x=w

theorem pair.before (e : pair a r (cut a c P (2*a+j)) x) (u : x≤a) :
    pair a r P x := by
  have d := (keepAB a c j P).2
  unfold pair left right at e
  rw [popEq (Q:=T a P) (l:=0) (r:=x) (fun i _ k => d i (by omega)),
      popEq (Q:=T a P) (l:=r+x) (r:=a) (fun i _ k => d i k)] at e
  exact e

theorem only.stay (h : only a r w P) (z : r≤a) (c j : Nat) :
    only a r w (cut a c P (2*a+j)) :=
  fun _ k p => h _ k (p.before (by omega))

theorem subTop {u : Nat} (v : u≤a) (low : ∀ i, top a P i → i<u) :
    num a P=pop (top a P) 0 u := by
  rw [num,Gap.add _ (j:=u) (by omega) v,pop0 (l:=u) (r:=a)
    (fun i l _ h => Nat.not_lt_of_le l (low i h)),Nat.add_zero]

structure Single (a c r m w : Nat) (P : Board) : Prop extends Bright a c r m w P where
  one : T a P 1
  two : T a P 2
  unique : only a r w P
  either : w=1 ∨ (∀ i, top a P i → i<w)
  leftC : top a P 0
  oddC : num a P%2=1

theorem Single.atW (s : Single a c r m w P) : num a (cut a c P w)%2=1 := by
  rw [s.prefixC s.pivot]
  rcases s.either with e|e
  · rw [popSingle (x:=0) (by omega) (by omega) s.leftC (by intro t l u _; omega)]
  rw [←subTop (by have := s.length; have := s.pivot; omega) e,s.oddC]

theorem Single.moveC (σ : Pass a c) (s : Single a c r m w P) (p : top a P i)
    (ih : ∀ y, cut a c P (2*a+i) y → Single a c r m w (duo a c P (2*a+i) y) →
      Loss a c σ.J (duo a c P (2*a+i) y)) : failed a c σ.J P (2*a+i) := by
  have := s.length; have := s.size; have := s.pivot; have := s.parity; have := s.rd
  by_cases z : i=0
  · subst i
    apply reply (y:=w) ⟨s.floor w (by omega),by unfold D; omega⟩
    rw [swap]
    exact s.cPair σ s.pivot s.strike s.z s.atW ((s.cutTop s.pivot 0).mpr ⟨p,by omega⟩) (.inl rfl)
  have g := s.oddC
  have e : pop (top a P) 1 a%2=0 := by
    rw [num,Gap.add _ (j:=1) (by omega) (by omega),
      popSingle (x:=0) (by omega) (by omega) s.leftC (by intro t l u _; omega)] at g
    omega
  have := s.bound (2*a+i) p
  obtain ⟨j,h,_,q,d⟩ := popOther (by omega) (by omega) p e
  have y := touches s.toCeiling i j q (Ne.symm d)
  have b := (s.trim i).trim j
  have := numCut s.toCeiling p; have := numCut (s.stay _) y
  have v (t) (k : t<a) (p : T a P t) : T a (duo a c P (2*a+i) (2*a+j)) t :=
    ((keepAB _ _ _ _).2 t k).mpr (((keepAB _ _ _ _).2 t k).mpr p)
  exact reply y (ih _ y ⟨b,v _ (by omega) s.one,v _ (by omega) s.two,
    (s.unique.stay s.wide c i).stay s.wide c j,s.either.imp_right (fun g _ t => g _ t.1.1),
    touches (s.stay _) j 0 (touches s.toCeiling i 0 s.leftC z) (by omega),by unfold duo; omega⟩)

theorem single (σ : Pass a c) (s : Single a c r m w P) : Loss a c σ.J P := by
  refine σ.steps (F:=Single a c r m w) s (fun _ q => σ.intact q.toParams q.floor) (n:=2*a+r) (fun _ q => q.bound) ?_
  intro Q z x p ih
  by_cases e : x<a
  · by_cases h : x≤r
    · exact z.opposition σ h z.z (fun v => by rw [z.unique x h v,z.atW])
    exact z.farSide σ (by omega) e z.back
  by_cases h : x<2*a
  · obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    exact z.middle σ z.one (.inl ⟨z.leftC,z.two⟩) (by omega) p
  obtain ⟨i,rfl⟩ : ∃ i, x=2*a+i := ⟨x-2*a,by omega⟩
  exact z.moveC σ p ih

theorem Bright.solo (σ : Pass a c) (s : Bright a c r m w P) (o : only a r w P)
    (v : ∀ i, top a P i → i<w) (l : top a P 0) (k : num a P%2=1) :
    Loss a c σ.J P := by
  by_cases e : w=1
  · exact s.small σ l v e
  have := s.parity
  exact single σ ⟨s,s.leftB 1 (by omega),s.leftB 2 (by omega),o,.inr v,l,k⟩
#print axioms single
end
end Layers
