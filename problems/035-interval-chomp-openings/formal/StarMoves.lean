import TwoStars
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

theorem Star.outside (s : Star a c r m P) (l : m≤x) (u : x<a) (p : P x) :
    Loss a c off (duo a c P x 0) := by
  have := s.length
  have := s.size
  have := s.eq
  have := s.away
  have := s.na
  have px : cut a c P x 0 := ⟨s.lower.1,by unfold D; omega⟩
  have bp := bd u p c
  have bq := bd (a:=a) (by omega) px c
  have z : endRow a (duo a c P x 0) := by
    intro j t; exact t.2 (.inr (.inr (by omega)))
  have q : Split a c r (duo a c P x 0) := ⟨((s.stay x).stay 0).field z,s.clear fun _ v => v.1.1⟩
  apply (loss q).mpr
  left
  refine ⟨by unfold duo; omega,?_,?_⟩
  · have e : low a r (duo a c P x 0)=0 := by
      apply pop0
      intro i _ h w; have t := w.2; unfold D at t; omega
    omega
  · have e : high a r (duo a c P x 0)=0 := by
      apply pop0
      intro i g h w
      have := s.highEnd _ g h w.1.1
      have t := w.1.2; unfold D at t; omega
    omega

theorem Star.both (s : Star a c r m P) :
    Loss a c off (duo a c P (a+0) (a+(a-1))) := by
  have := s.rd
  have := s.pos
  have := s.na
  have := s.nb
  have k := ld s.toRange (by omega) s.firstB
  have q := hd s.toRange (x:=a-1) (by omega) (by omega)
    ((topMove (a:=a) (x:=0) (P:=P) (c:=c) (j:=a-1) (by omega) (by omega)).mpr ⟨s.lastB,by omega⟩)
  have z : endRow a (duo a c P (a+0) (a+(a-1))) :=
    noRoof (fun _ g => Nat.not_lt_zero _ (cutB s.toCeiling (by omega) g)) _ _
  have j : high a r P=1 := popSingle (by omega) (by omega) s.lastB s.highEnd
  have f : Split a c r (duo a c P (a+0) (a+(a-1))) :=
    ⟨((s.stay _).stay _).field z,s.clear fun _ v => v.1.1⟩
  apply (loss f).mpr
  refine .inl ?_
  unfold even duo
  rw [intact,intact]; omega

theorem Star.moveA (s : Star a c r m P) (u : x<a) (p : P x)
    (ih : ∀ y, cut a c P x y → Star a c r m (duo a c P x y) → Loss a c off (duo a c P x y)) :
    losesAfter a c P x := by
  have := s.length
  have := s.pos
  have := s.size
  have := s.away
  have := s.cm
  by_cases i : x=0
  · subst x
    have q := s.lower.2 m (by omega) (by omega)
    apply answer (y:=m) ⟨q,by unfold D; omega⟩
    rw [swap]; exact s.outside (by omega) (by omega) q
  by_cases l : m≤x
  · exact answer ⟨s.lower.1,by unfold D; omega⟩ (s.outside l u p)
  by_cases k : x=1 ∨ ¬P 1
  · exact answer ⟨s.C0,by unfold D; omega⟩ (s.zeroReply s.na p (by omega) (by omega) k)
  have q : cut a c P x 1 := ⟨Classical.byContradiction (fun v => k (.inr v)),
    by have : x≠1 := fun h => k (.inl h); unfold D; omega⟩
  have t := s.inner (x:=x) (by omega) (by omega)
  have f := t.inner (x:=1) (by omega) (by omega)
  obtain ⟨b,w⟩ := removeInner t.toRoof t.firstB (x:=1) (by omega) (by omega) (.inl rfl)
  have h : top a (duo a c P x 1) 0 := by
    exact ⟨⟨s.C0,by unfold D; omega⟩,by unfold D; omega⟩
  have d : num a (duo a c P x 1)=1 := popSingle (by omega) (by omega) h (fun j _ _ => w j)
  have := s.na
  have := bd u p c
  have := bd (a:=a) (by omega) q c
  exact answer q (ih _ q ⟨f,by unfold duo; omega,by unfold duo; omega,h,by omega⟩)

theorem Star.moveC (s : Star a c r m P) (p : top a P i)
    (ih : ∀ y, cut a c P (2*a+i) y → Star a c r m (duo a c P (2*a+i) y) →
      Loss a c off (duo a c P (2*a+i) y)) :
    losesAfter a c P (2*a+i) := by
  have := s.length
  have := s.pos
  have := s.size
  by_cases e : i=0
  · subst i
    obtain ⟨x,l,u,q,t⟩ : ∃ x, 0<x ∧ x<m ∧ P x ∧ (x=1 ∨ ¬P 1) := by
      by_cases h : P 1
      · exact ⟨1,by omega,by omega,h,.inl rfl⟩
      obtain ⟨x,l,u,q⟩ := s.extra s.na
      exact ⟨x,l,u,q,.inr h⟩
    apply answer (y:=x) ⟨q,by unfold D; omega⟩
    rw [swap]; exact s.zeroReply s.na q l u t
  have g := s.stay (2*a+i)
  have i0 : top a (cut a c P (2*a+i)) 0 :=
    ⟨s.C0,by unfold D; omega⟩
  have := numCut s.toCeiling p
  have := s.nc
  have w : num a (cut a c P (2*a+i))%2=0 := by omega
  obtain ⟨j,_,u,t,k⟩ := popOther (by omega) (by omega) i0 w
  have := numCut g.toCeiling t
  have v0 : top a (duo a c P (2*a+i) (2*a+j)) 0 := ⟨i0,by unfold D; omega⟩
  obtain ⟨l,b⟩ := keepAB a c i P
  obtain ⟨t',p'⟩ := keepAB a c j (cut a c P (2*a+i))
  have fb := s.sub (g.stay (2*a+j)) (fun _ w => w.1.1)
    (((p' _ (by omega)).trans (b _ (by omega))).mpr s.firstB)
    (((p' _ (by omega)).trans (b _ (by omega))).mpr s.lastB)
  have lb : low a r (duo a c P (2*a+i) (2*a+j))=low a r P :=
    popEq fun z _ d => (p' _ (by omega)).trans (b _ (by omega))
  exact answer t (ih _ t ⟨fb,by unfold duo; rw [t',l,s.na],by rw [lb,s.nb],v0,by unfold duo; omega⟩)
end
end Layers
