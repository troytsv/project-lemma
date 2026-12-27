import TwoLevels
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

def back (a c r : Nat) (P : Board) := ∃ x, P x ∧ rule a r (cut a c P x)

theorem killLow (s : Field a c r P) (m : low a r P≠0) :
    P 0 ∧ low a r (cut a c P 0)=0 ∧ high a r (cut a c P 0)=high a r P := by
  obtain ⟨i,_,h,p⟩ := popPoint m
  have := s.wide
  have := s.pos
  refine ⟨s.force _ (by omega) p 0 (by omega) (by omega),pop0 ?_,popEq ?_⟩
  · intro z _ u; rw [hitLow s.toRange (by omega) u]; omega
  · intro z l u; rw [hitHigh s.toRange (by omega) (by omega) l u]
    exact and_iff_left (by omega)

theorem killHigh (s : Field a c r P) (m : high a r P≠0) :
    P r ∧ r<a ∧ low a r (cut a c P r)=low a r P ∧ high a r (cut a c P r)=0 := by
  obtain ⟨i,k,h,p⟩ := popPoint m
  have := s.short
  refine ⟨s.force _ h p r k (by omega),by omega,popEq ?_,pop0 ?_⟩
  · intro z _ u; rw [hitLow s.toRange (by omega) u]; exact and_iff_left u
  · intro z l u; rw [hitHigh s.toRange (by omega) (by omega) l u]; omega

theorem flat (s : Field a c r P) (m : low a r P%2=0) (n : high a r P%2=0)
    (u : bot a P%2=1) : back a c r P := by
  have := s.pos
  have := s.wide
  by_cases ml : low a r P≠0
  · have ⟨p,t,h⟩ := killLow s ml
    have := bd (a:=a) (by omega) p c
    exact ⟨0,p,.inl ⟨by omega,by omega,by omega⟩⟩
  by_cases nh : high a r P≠0
  · have ⟨p,k,l,t⟩ := killHigh s nh
    have := bd k p c
    exact ⟨r,p,.inl ⟨by omega,by omega,by omega⟩⟩
  obtain ⟨x,_,h,q⟩ := popPoint (P:=P) (l:=0) (r:=a) (by unfold bot at u; omega)
  have := bd h q c
  refine ⟨x,q,.inl ⟨by omega,?_,?_⟩⟩
  · have l : low a r (cut a c P x)=0 := by
      apply pop0
      intro z b d p; exact ml (Nat.ne_of_gt (contains b d (show T a P z from p.1)))
    omega
  · have t : high a r (cut a c P x)=0 := by
      apply pop0
      intro z b d p; exact nh (Nat.ne_of_gt (contains b d (show T a P z from p.1)))
    omega

theorem mixed (s : Field a c r P) (e : low a r P%2≠high a r P%2) : back a c r P := by
  have := s.pos
  have := s.wide
  by_cases b : bot a P%2=0
  · by_cases m : low a r P%2=1
    · obtain ⟨i,_,h,p⟩ := popPoint (show low a r P≠0 by omega)
      have := ld s.toRange h p
      have := intact (a:=a) (P:=P) i c
      exact ⟨a+i,p,.inl ⟨by omega,by omega,by omega⟩⟩
    obtain ⟨i,l,h,p⟩ := popPoint (show high a r P≠0 by omega)
    have := hd s.toRange l h p
    have := intact (a:=a) (P:=P) i c
    exact ⟨a+i,p,.inl ⟨by omega,by omega,by omega⟩⟩
  by_cases m : low a r P%2=1
  · have ⟨p,t,h⟩ := killLow s (by omega)
    have := bd (a:=a) (by omega) p c
    exact ⟨0,p,.inl ⟨by omega,by omega,by omega⟩⟩
  have ⟨p,k,l,t⟩ := killHigh s (by omega)
  have := bd k p c
  exact ⟨r,p,.inl ⟨by omega,by omega,by omega⟩⟩

theorem free (s : Field a c r P) (p : T a P b) (q : T a P j)
    (b0 : b<r) (sep : b+r≤j) (h : j<a)
    (k : (bot a P+b+1+r)%2=1) :
    ∃ x, P x ∧ x<a ∧ b<x ∧ (x+r≤j ∨ j<x) := by
  have := s.wide
  have := s.pos
  apply Classical.byContradiction; intro no
  have left : pop P 0 (b+1)=b+1 := by
    rw [popfull (fun z _ u => s.force _ (by omega) p z (by omega) (by omega)),Nat.sub_zero]
  have mid : pop P (b+1) (j-r+1)=0 := by
    apply pop0; intro z l u w
    exact no ⟨z,w,by omega,by omega,by omega⟩
  have right : pop P (j-r+1) (j+1)=r := by
    rw [popfull (fun z l u => s.force _ h q z (by omega) (by omega))]; omega
  have top : pop P (j+1) a=0 := by
    apply pop0; intro z l u w
    exact no ⟨z,w,u,by omega,by omega⟩
  unfold bot at k
  rw [Gap.add _ (j:=b+1) (by omega) (by omega),
      Gap.add _ (l:=b+1) (j:=j-r+1) (by omega) (by omega),
      Gap.add _ (l:=j-r+1) (j:=j+1) (by omega) (by omega),left,mid,right,top] at k
  omega

theorem twoOdd (s : Split a c r P) (m : low a r P%2=1) (n : high a r P%2=1)
    (z : ¬odd a r P) : back a c r P := by
  obtain ⟨b,u⟩ := firstOf (show low a r P≠0 by omega)
  obtain ⟨j,l,h,p,maxj⟩ := Gap.popmax (show high a r P≠0 by omega)
  have f := s.gap _ u.1 u.2.1 _ l h p
  have d := u.1
  have := s.short
  have := s.wide
  have := s.pos
  have k : (bot a P+b+1+r)%2=1 := by
    have : (bot a P+b+1+r)%2≠0 := fun e => z ⟨m,n,b,u,e⟩
    omega
  suffices hx : ∃ x, P x ∧ x<a ∧ b<x ∧ low a r (cut a c P x)%2=1 ∧
      high a r (cut a c P x)%2=1 by
    obtain ⟨x,q,v,g,s1,s2⟩ := hx
    have := bd v q c
    exact ⟨x,q,.inr ⟨s1,s2,b,⟨d,(hitLow s.toRange v d).mpr ⟨u.2.1,g⟩,
      fun _ e w => u.2.2 _ e w.1⟩,by omega⟩⟩
  by_cases e : ∃ i, b<i ∧ i<r ∧ T a P i
  · obtain ⟨i,l',h',p'⟩ := e
    have hole : low a r (cut a c P (b+1))=1 := by
      refine popSingle (by omega) d ((hitLow s.toRange (by omega) d).mpr ⟨u.2.1,by omega⟩) ?_
      intro t _ g q; have := (hitLow s.toRange (by omega) g).mp q
      have := u.le this.1; omega
    have hi : high a r (cut a c P (b+1))=high a r P := by
      apply popEq
      intro t g w; rw [hitHigh s.toRange (by omega) (by omega) g w]
      exact ⟨fun q => q.1,fun q => ⟨q,by have := s.gap _ h' p' _ g w q; omega⟩⟩
    exact ⟨b+1,s.force _ (by omega) p' _ (by omega) (by omega),by omega,by omega,by omega,by omega⟩
  by_cases g : ∃ t, r≤t ∧ t<j ∧ T a P t
  · obtain ⟨t,o,v,q⟩ := g
    have f' := s.gap _ d u.2.1 _ o (by omega) q
    have ans := s.force t (by omega) q (j-r) (by omega) (by omega)
    have hh : high a r (cut a c P (j-r))=1 := by
      refine popSingle l h ((hitHigh s.toRange (by omega) (by omega) l h).mpr ⟨p,by omega⟩) ?_
      intro z i d w
      obtain ⟨q',e'⟩ := (hitHigh s.toRange (by omega) (by omega) i d).mp w
      have : z≤j := Nat.le_of_not_gt fun k => maxj _ k d q'
      omega
    have lo : low a r (cut a c P (j-r))=low a r P := by
      apply popEq; intro i _ d; rw [hitLow s.toRange (by omega) d]
      exact ⟨fun h => h.1,fun w => ⟨w,by have := s.gap _ d w _ o (by omega) q; omega⟩⟩
    exact ⟨j-r,ans,by omega,by omega,by omega,by omega⟩
  obtain ⟨x,q,ux,bx,sep⟩ := free s.toField u.2.1 p d f h k
  have lo : low a r (cut a c P x)=1 := by
    refine popSingle (by omega) d ((hitLow s.toRange ux d).mpr ⟨u.2.1,bx⟩) ?_
    intro t _ v w
    exact Nat.le_antisymm (Nat.le_of_not_gt fun j => e ⟨t,j,v,w.1⟩) (u.le w.1)
  have hi : high a r (cut a c P x)=1 := by
    refine popSingle l h ⟨p,by rw [s.compare ux h]; omega⟩ ?_
    intro t i v w
    exact Nat.le_antisymm (Nat.le_of_not_gt fun j => maxj _ j v w.1)
      (Nat.le_of_not_gt fun k => g ⟨_,i,k,w.1⟩)
  exact ⟨x,q,ux,bx,by omega,by omega⟩
end
end Layers
