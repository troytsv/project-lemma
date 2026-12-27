import CrossTip
import CrossSecond
import GapPassBlock
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable (s:Bounds a c k n) (h:Form a c k n i j b P)
include s h

theorem Form.blocked (d:hard n j b) :
    ∃ y,5*a<y ∧ y<5*a+b ∧ Answer a c P (3*a+b) y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  have p:=h.sign.mpr d
  unfold hard at d
  obtain ⟨y,l,u,q,hmin⟩:=popMin (P:=P) (l:=5*a+1) (r:=5*a+b) (by omega)
  let R:=duo a c P (3*a+b) y
  have low:Room a c (3*a) R:=CrestPass.kept s.toSize (h.foot s).room (by omega) (by omega)
  refine ⟨y,by omega,u,h.f.haveAt _ (by omega) (by omega),⟨q,by unfold D;omega⟩,
    Block.loss (ℓ:=b) s low (by omega) ?_ ?_ (fun _ t=>h.cap _ t.1.1) ?_ ?_⟩
  · intro z w;unfold duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold D;omega
  · intro z t v;unfold duo cut D;rw [h.top z t v];omega
  · have e:=popDrop (Q:=R) l u q (by
      intro z l u;simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega)
    unfold R at e;omega
  intro _ v
  have : 5*a+1≠y:=fun e=>v.2 (.inl e.symm)
  exact hmin _ (Nat.le_refl _) (by omega) v.1.1

theorem Form.shave (lx:5*a<x) (ly:5*a<y) (p:P x) (q:P y) (ne:x≠y) :
    Form a c k n i j b (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  have bx:=h.cap _ p;have by':=h.cap _ q
  have eq(z)(u:z<5*a+b) : duo a c P x y z ↔ P z ∧ z≠x ∧ z≠y:=by
    simp only [duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  refine ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),fun z l u=>
    (eq _ (by omega)).mpr ⟨h.f.haveAt _ l u,by omega,by omega⟩⟩,h.bnd,?_,fun z p=>h.cap _ p.1.1,?_⟩
  · intro z l u;rw [eq _ (by omega),and_iff_left (by omega),h.top z l u]
  have tx:=popDrop (Q:=cut a c P x) (by omega:5*a+1≤x) bx p (by
    intro z l u;unfold cut D;exact and_congr_right fun _=>by omega)
  have ty:=popDrop (Q:=duo a c P x y) (by omega:5*a+1≤y) by' (show cut a c P x y from ⟨q,by unfold D;omega⟩)
    (by intro z l u;unfold duo;generalize cut a c P x = W;unfold cut D;exact and_congr_right fun _=>by omega)
  rw [←h.sign];omega

omit s h in
theorem play (s:Bounds a c k n) (h:Form a c k n i j b P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  induction t:count P (6*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases l:x≤3*a
    · exact CoastPass.initial s.toSize s.e h.f (by omega) l ⟨p,r⟩
    by_cases v:x<4*a-n
    · obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
      by_cases e:n<z
      · exact (CoastPass.center s.toSize s.e h.f (by omega) (j:=z) e (by omega)).reject ⟨p,r⟩
      rcases h.select s (by omega:1≤z) (by omega) with g|⟨d,rfl⟩
      · exact g ⟨p,r⟩
      obtain ⟨_,_,_,g⟩:=h.blocked s d
      exact g.reject ⟨p,r⟩
    by_cases v:x<4*a-1
    · exact h.shoulder s (by omega) v ⟨p,r⟩
    by_cases u:x≤4*a
    · exact h.tip s (by omega) u ⟨p,r⟩
    by_cases w:x=4*a+1
    · subst x;exact (h.foot s).head s ⟨p,r⟩
    by_cases w:x=4*a+2
    · subst x;exact h.second s ⟨p,r⟩
    by_cases z:x≤5*a
    · exact (h.foot s).duck s (by omega) z p (.inl ((h.top _ (by omega) (by omega)).mpr (by omega))) ⟨p,r⟩
    have bx:=h.cap _ p
    by_cases other:∃ y,5*a<y ∧ P y ∧ y≠x
    · obtain ⟨y,ly,q,ne⟩:=other
      have :=h.cap _ q
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (6*a) (by omega)
      exact (recursion.mp r).2 ⟨_,⟨q,by unfold D;omega⟩,ih _ (t ▸ dec)
        (h.shave s (by omega) ly p q ne.symm) rfl⟩
    have one:=popSingle (by omega:5*a+1≤x) bx p
      (fun y a b q=>Classical.byContradiction fun e=>other ⟨y,by omega,q,e⟩)
    obtain ⟨y,ly,uy,g⟩:=h.blocked s (h.sign.mp (by omega))
    have :y=x:=Classical.byContradiction fun e=>other ⟨y,ly,g.2.1.1,e⟩
    subst y
    exact (g.flip (by unfold D;omega)).reject ⟨p,r⟩

#print axioms Form.blocked
#print axioms Form.shave
#print axioms play
end
end Screen.Coast.Cross
