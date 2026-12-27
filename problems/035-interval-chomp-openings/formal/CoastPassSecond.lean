import CoastPassThird
namespace Screen.Coast.Wing
open Interval Layers Current.Wide.Arch
open Screen.DuoPass
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


theorem bare (s : Bounds a c k n) (g : Checks a c k n) (l : a-2≤x) (u : x<a) :
    ¬Loss a c off (raised a c n x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have p : raised a c n x (5*a+(n-1)) := by
    right; rw [Nat.add_sub_cancel_left]
    exact ⟨by omega,by omega,.inr rfl⟩
  have t:=clearEven s g l u (W:=DuoPass.nil) (by intro _ h;contradiction)
    (by rw [pop0 (by intro _ _ _ m;contradiction)])
  have z : augment (clear a c n x) DuoPass.nil=clear a c n x := by
    funext;unfold augment DuoPass.nil;simp
  rw [z] at t
  exact fun w=>(recursion.mp w).2 ⟨_,p,t⟩

theorem dropLast (s : Bounds a c k n) (l : a-2≤x) (u : x<a)
    (v : inside (5*a+(k+2)) (5*a+x) W)
    (e : pop W (5*a+(k+2)) (5*a+x)%2=1) :
    ∃ z V, cut a c (augment (raised a c n x) W) (5*a+(n-1)) z ∧
      duo a c (augment (raised a c n x) W) (5*a+(n-1)) z=augment (clear a c n x) V ∧
      inside (5*a+(k+2)) (6*a-2) V ∧ pop V (5*a+(k+2)) (6*a-2)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨z,b,h,p,r⟩:=Gap.popmax (by omega : pop W (5*a+(k+2)) (5*a+x)≠0)
  let V : Board := fun t=>W t ∧ t≠z
  have d : pop V (5*a+(k+2)) (5*a+x)+1=pop W (5*a+(k+2)) (5*a+x) :=
    popDrop b h p (fun _ _ _=>Iff.rfl)
  have t (y) (q : V y) : y<z := by
    have :=q.2
    exact Nat.lt_of_not_ge fun f=>r y (by omega) (v _ q.1).2 q.1
  refine ⟨z,V,⟨.inr p,by unfold D;omega⟩,?_,fun y q=>⟨(v _ q.1).1,by have :=t y q;omega⟩,?_⟩
  · funext y;apply propext
    refine ⟨?_,?_⟩
    · rintro ⟨⟨m|m,f⟩,d⟩
      · exact .inl ⟨m,f⟩
      exact .inr ⟨m,by unfold D at d;omega⟩
    rintro (⟨m,f⟩|q)
    · have := (heavy s (x:=x) (by omega)).cap y m
      exact ⟨⟨.inl m,f⟩,by unfold D;omega⟩
    have :=t _ q;have :=(v _ q.1).1
    exact ⟨⟨.inr q.1,by unfold D;omega⟩,by unfold D;omega⟩
  by_cases m : 5*a+x≤6*a-2
  · rw [Rim.popAdd V (by omega : 5*a+(k+2)≤5*a+x) m,pop0
      (P:=V) (l:=5*a+x) (by intro y l h q;have :=t y q;omega)]
    omega
  rw [Rim.popAdd V (by omega : 5*a+(k+2)≤6*a-2) (by omega : 6*a-2≤5*a+x),
    pop0 (P:=V) (l:=6*a-2) (by intro y l h q;have :=t y q;omega)] at d
  omega

theorem odd (s : Bounds a c k n) (g : Checks a c k n) (l : a-2≤x) (u : x<a)
    (v : inside (5*a+(k+2)) (5*a+x) W)
    (e : pop W (5*a+(k+2)) (5*a+x)%2=1) :
    Loss a c off (augment (raised a c n x) W) := by
  have d:=heavy s l
  refine carry d.cap (by omega) v e ?_ (fun _=>bare s g l u)
  intro V h z b r
  by_cases h₀ : b=5*a+(n-1)
  · subst b
    obtain ⟨y,T,p,q,a₀,b₀⟩:=dropLast s l u h z
    have t:=clearEven s g l u a₀ b₀
    intro w
    exact (recursion.mp w).2 ⟨_,p,by change Loss a c off (duo _ _ _ _ _);rwa [q]⟩
  exact turns s d (g.first x l u) (heavyRule s l u) h b r h₀

#print axioms odd
end
end Screen.Coast.Wing
