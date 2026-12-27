import Quay
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {e : Nat}

theorem Pier.finish (σ : Pass a c) (s : Pier a c r m e P) (h : e+i=1) (nf : ¬T a P (a-1)) :
    failed a c σ.J P (a+i) := by
  have := s.big; have := s.away; have := s.length
  obtain ⟨f,b,k,endB⟩ := s.terminal.resolve_left nf
  have u : m<a := by omega
  have v : i<a := by omega
  have n := (s.rest m (by omega)).mpr (by omega)
  let Q := drop2 a c (tuck a r P) i m
  have d := s.trim.pairB v u (s.get (by omega) (by omega)) (s.get (by omega) (by omega)) (by omega)
  have lo (j) (l : j<m) : T a Q j ↔ 2≤j := by
    rw [show Q=duo a c (tuck a r P) (a+i) (a+m) from rfl,Tpair v u (by omega),
      tuckB _ (by omega),s.rest _ (by omega)]
    omega
  have hi (j) (l : r≤j) (w : j<a) : T a Q j ↔ j<r+f := by
    rw [show Q=duo a c (tuck a r P) (a+i) (a+m) from rfl,Tpair v u w,tuckB _ w]
    obtain ⟨x,hx⟩ : ∃ x, j=r+x := ⟨j-r,by omega⟩
    rw [hx,endB x (by omega)]; omega
  apply reply ((topMove v u).mpr ⟨n,by omega⟩)
  change Loss a c σ.J (drop2 a c P i m)
  rw [s.roofBand (Nat.le_refl m) (by omega)]
  change Loss a c σ.J Q
  have g : endRow a Q := by
    intro j p
    have := (s.lowTop _).mp p.1.1
    have := cutB s.trim.toCeiling v p.1
    omega
  apply σ.foot d g (s.space v u (s.get (by omega) (by omega)) (s.get (by omega) (by omega)) (by omega))
  apply Deck.blunt (P:=Q) d g _ (.inr ?_)
  · intro x l p
    have := (pair.ext s.toParams l p).2
    obtain ⟨x1,x2⟩ := p
    obtain ⟨j,_,v1,v2⟩ := popPoint (show Layers.left a Q x≠0 by omega)
    have := (lo _ (by omega)).mp v2
    obtain ⟨y,y1,y2,y3⟩ := popPoint (show right a r Q x≠0 by omega)
    have := (hi y (by omega) y2).mp y3
    unfold Layers.left at x1
    rw [Gap.add _ (j:=2) (by omega) (by omega),
      pop0 (l:=0) (r:=2) (by intro i _ u t; have := (lo i (by omega)).mp t; omega),
      popfull (l:=2) (r:=x) (fun j d w => (lo j (by omega)).mpr d)] at x1
    unfold right at x2
    rw [Gap.add _ (j:=r+f) (by omega) (by omega),
      popfull (l:=r+x) (r:=r+f) (fun j d w => (hi j (by omega) (by omega)).mpr w),
      pop0 (l:=r+f) (r:=a) (by intro i h u t; have := (hi i (by omega) u).mp t; omega)] at x2
    omega
  · intro t
    have := uniqueAt (by omega) (by omega) ((lo 2 (by omega)).mpr (by omega))
      t.1 (by omega) (by omega) ((lo 3 (by omega)).mpr (by omega))
    omega

theorem Pier.opening (σ : Pass a c) (s : Pier a c r m e P) (h : e+i=1) :
    failed a c σ.J P (a+i) := by
  by_cases d : T a P (a-1)
  · exact s.start σ h d
  exact s.finish σ h d
#print axioms Pier.opening
end
end Layers
