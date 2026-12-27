import FanPassOdd
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
variable {j : Nat}
theorem Frame.prefix (_s : Size a c) (m : Frame a c j P)
    (_b : i<a-c) : split a c i (cut a c P i) := by
  rintro z ⟨p,d⟩;have := m.bound _ p;unfold D at d;omega

theorem Frame.leastOdd (s : Size a c) (m : Frame a c j P)
    (b : i<a-c) (e : least a i (cut a c P i) u) :
    u%2=1 ∨ c-1≤u := by
  have := s.width;have := s.offset;have := s.even
  have := e.1
  by_cases r : u%2=1 ∨ c-1≤u
  · exact r
  have ne : u≠0 := by intro h;subst u;exact m.na e.2.1.1
  have v := (m.lowPair (a+(u-1)) (a+u) ⟨by omega,by omega,by omega,by omega⟩).mpr e.2.1.1
  exact False.elim (e.2.2 _ (by omega) (survives v (by omega) (by omega)))

theorem Frame.odd (s : Size a c) (m : Frame a c j P) (g : Legal a c P)
    (l : 3≤i) (b : i<a-c) (w : low a i (cut a c P i)%2=1)
    (f : far a c i (cut a c P i)%2=1) : Win a c (cut a c P i) := by
  have := s.width;have := s.offset;have := s.even
  obtain ⟨v,h⟩ := farEnd s f
  have := h.1; have := h.2.1
  have e : i%2=0 := by
    by_cases e : i%2=0
    · exact e
    have p : Kept P (Adj (a+1) (a+i)) := by
      intro x y k
      apply m.lowPair;unfold Adj at *;omega
    have ev := evenBlock (by omega) p
    unfold low at w
    rw [cPop (by omega) (by omega),popAdd _ (j:=a+1) (by omega) (by omega),
      pop0 (r:=a+1) (by intro z _ _ q; exact m.na ((show z=a by omega) ▸ q))] at w
    omega
  obtain ⟨y,lo,up,py,my⟩ := popMin (P:=cut a c P i) (l:=a) (r:=a+i)
    (by unfold low at w;omega)
  have u : least a i (cut a c P i) (y-a) := by
    refine ⟨by omega,?_,fun _ _ => my _ (by omega) (by omega)⟩
    rwa [Nat.add_sub_of_le lo]
  have := m.leastOdd s b u
  have cp : far a c i (cut a c P i)=far a c i P := by
    apply popEq
    intro z l k;exact ⟨fun q => q.1,fun q => ⟨q,by unfold D;omega⟩⟩
  obtain ⟨z,d,ev⟩ := crossing s m.highPair (by omega) e (cp ▸ f)
  have hz : last a c i (cut a c P i) z := by
    have := d.1;have := d.2.1
    exact ⟨d.1,d.2.1,⟨d.2.2.1,by unfold D;omega⟩,fun v l b q => d.2.2.2 v l b q.1⟩
  have n := grMiss s b (P:=cut a c P i) (by
    intro z u;exact ⟨fun q r => q.2 (.inl r.symm),fun r => survives (m.row _ u) r (by omega)⟩)
  exact oddToT s (step g _) (survives m.t (by omega) (by omega)) b
    (fun _ q => (m.prefix s b _ q).imp_right Or.inl) w f u hz (by omega)

theorem Frame.attack (s : Size a c) (m : Frame a c j P) (g : Legal a c P)
    (b : i<a-c) : Win a c (cut a c P i) := by
  have := s.width;have := s.offset
  have t := survives (a:=a) (c:=c) (x:=i) m.t (by omega) (by omega)
  by_cases e : i=0
  · subst i;exact Play.exit ⟨t,.inl (gone _ _ _ _)⟩
  have z := survives (a:=a) (c:=c) (x:=i) (m.row 0 (by omega)) (by omega) (by omega)
  have na : ¬cut a c P i a := fun p => m.na p.1
  by_cases e1 : i=1
  · subst i
    exact Play.exit ⟨t,.inr ⟨iff_of_false (gone _ _ _ _) (fun n =>
      n (survives (m.row _ (by omega)) (by omega) (by omega))),na,
      fun v => v.2 (by unfold D;omega)⟩⟩
  have o := survives (a:=a) (c:=c) (x:=i) (m.row 1 (by omega)) (by omega) (by omega)
  have n := grMiss s b (P:=cut a c P i) (by
    intro z u;exact ⟨fun q r => q.2 (.inl r.symm),fun r => survives (m.row _ u) r (by omega)⟩)
  by_cases e2 : i=2
  · subst i
    by_cases q : cut a c P 2 (a+1)
    case neg => exact Play.exit ⟨t,.inr ⟨iff_of_true o (gone _ _ _ _),na,q⟩⟩
    have v := survives (a:=a) (c:=c) (x:=2) (m.row (a-c-1) (by omega)) (by omega) (by omega)
    refine Play.pick v (single s (pair g _ _) (survives t (by omega) (by omega)) ?_
      (survives z (by omega) (by omega)) (survives o (by omega) (by omega))
      (fun f => gone _ _ _ _ f.1) (survives q (by omega) (by omega))
      (by have := grDrop (a:=a) (c:=c) v (by omega);omega))
    intro y p;have := m.prefix s b _ p.1;have := p.2;unfold D at this
    have ne : y≠a := fun v => na (v ▸ p.1)
    omega
  have d := survives (a:=a) (c:=c) (x:=i) (m.row 2 (by omega)) (by omega) (by omega)
  by_cases ev : low a i (cut a c P i)%2=0
  · exact dropFar s (step g _) t b (m.prefix s b) n z o d na
      (fun h => by have := m.leastOdd s b h;omega) ev
  by_cases op : far a c i (cut a c P i)%2=1
  · exact m.odd s g (by omega) b (by omega) op
  obtain ⟨y,lo,up,py,my⟩ := popMin (P:=cut a c P i) (l:=a) (r:=a+i)
    (by unfold low at ev;omega)
  have u : least a i (cut a c P i) (y-a) := by
    refine ⟨by omega,?_,fun _ _ => my _ (by omega) (by omega)⟩
    rwa [Nat.add_sub_of_le lo]
  have := m.leastOdd s b u
  exact oddToWings s (step g _) t b (m.prefix s b) n z o d na (by omega) u (by omega)
#print axioms Frame.attack
end
end Rim.Fans
