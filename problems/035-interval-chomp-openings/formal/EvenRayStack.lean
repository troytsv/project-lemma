import EvenRayBase
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

theorem rowPair (lx : l≤x) (ux : x<l+a) (p : P x) (e : pop P l (l+a)%2=0) :
    ∃ y, l≤y ∧ y<l+a ∧ P y ∧ y≠x ∧ (P l → x=l ∨ y=l) := by
  by_cases g : P l ∧ x≠l
  · exact ⟨l,by omega,by omega,g.1,Ne.symm g.2,fun _ => .inr rfl⟩
  obtain ⟨y,h,k,q,t⟩ := popOther lx ux p e
  exact ⟨y,h,k,q,t,fun u => .inl (Classical.byContradiction (fun n => g ⟨u,n⟩))⟩

theorem dropPair (lx : l≤x) (ux : x<l+a) (p : P x) (e : pop P l (l+a)%2=0)
    (ly : l≤y) (uy : y<l+a) (q : P y) (ne : y≠x) :
    pop (duo a c P x y) l (l+a)%2=0 ∧ pop (duo a c P x y) l (l+a)<pop P l (l+a) := by
  have t := popDrop (Q:=cut a c P x) lx ux p (by
    intro z h k; exact and_congr_right (fun _ => by unfold D; omega))
  have v := popDrop (Q:=duo a c P x y) ly uy (show cut a c P x y from ⟨q,by unfold D; omega⟩)
    (by intro z h k; exact and_congr_right (fun _ => by unfold D; omega))
  omega

theorem below (u : l+a≤x) (v : l+a≤y) : pop (duo a c P x y) l (l+a)=pop P l (l+a) := by
  apply popEq; intro z _ w; unfold duo cut D
  constructor
  · exact fun h => h.1.1
  exact fun h => ⟨⟨h,by omega⟩,by omega⟩

/- A₀ erases B and C. If C survives then B₀ is present and erases C.
   A pair in a higher level never changes lower counts. -/
theorem stack (s : Size a c r m) (ab : pop P 0 (0+a)%2=0)
    (bb : pop P a (a+a)%2=0) (cb : pop P (2*a) (2*a+a)%2=0)
    (bnd : ∀ z, P z → z<a+r ∨ 2*a≤z ∧ z<2*a+r)
    (zero : P 0) (mid : ∀ z, 2*a≤z → P z → P a) : Loss a c off P := by
  have := s.am; have := s.mc; have := s.m3
  induction eq : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine .all (fun h => h) ?_
    intro x p
    have hx := bnd x p
    by_cases g : x<a
    · obtain ⟨y,l,u,q,t,f⟩ := rowPair (Nat.zero_le _) (by omega) p ab
      refine .pick (x:=y) ⟨q,by unfold D; omega⟩ ?_
      have vv := f zero
      have bound : ∀ z, duo a c P x y z → z<a := by
        rintro z ⟨⟨u,i⟩,j⟩; have := bnd z u; unfold D at i j; omega
      have e := (dropPair (c:=c) (Nat.zero_le _) (by omega) p ab l u q t).1
      rw [Nat.zero_add] at e
      exact evenRows s (fun z h => Nat.lt_of_lt_of_le (bound z h) (by omega)) e
        (by rw [pop0 (fun j _ _ h => by have := bound (a+j) h; omega)])
        (fun j _ u => by have := bound (a+j) u; omega)
        (fun j _ u => by have := bound (a+j) u; omega)
    by_cases k : x<2*a
    · obtain ⟨y,l,u,q,t,f⟩ := rowPair (by omega) (by omega) p bb
      refine .pick (x:=y) ⟨q,by unfold D; omega⟩ ?_
      have bound : ∀ z, duo a c P x y z → z<a+r := by
        rintro z ⟨⟨v,i⟩,j⟩
        rcases bnd z v with h|⟨h,h'⟩
        · exact h
        have := f (mid _ h v); unfold D at i j; omega
      have ae := below (l:=0) (P:=P) (c:=c) (a:=a) (x:=x) (y:=y) (by omega) (by omega)
      have be := (dropPair (c:=c) (by omega) (by omega) p bb l u q t).1
      have h0 : duo a c P x y 0 := ⟨⟨zero,by unfold D; omega⟩,by unfold D; omega⟩
      have mid' : ∀ z, 2*a≤z → duo a c P x y z → duo a c P x y a := by
        intro z w m; have := bound z m; omega
      have ce := pop0 (P:=duo a c P x y) (l:=2*a) (r:=2*a+a)
        (by intro z h _ v; have := bound z v; omega)
      have dec : count (duo a c P x y) (3*a)<count P (3*a) :=
        size_down (fun _ h => h.1.1) p (fun t => t.1.2 (.inl rfl)) _ (by omega)
      exact ih (P:=duo a c P x y) _ (eq ▸ dec) (by omega) be (by omega) (fun z h => .inl (bound z h)) h0 mid' rfl
    obtain ⟨y,l,u,q,t,_⟩ := rowPair (by omega) (by omega) p cb
    refine .pick (x:=y) ⟨q,by unfold D; omega⟩ ?_
    have ae := below (l:=0) (P:=P) (c:=c) (a:=a) (x:=x) (y:=y) (by omega) (by omega)
    have be := below (l:=a) (P:=P) (c:=c) (a:=a) (x:=x) (y:=y) (by omega) (by omega)
    have ce := (dropPair (c:=c) (by omega) (by omega) p cb l u q t).1
    have dec : count (duo a c P x y) (3*a)<count P (3*a) :=
      size_down (fun _ h => h.1.1) p (fun t => t.1.2 (.inl rfl)) _ (by omega)
    refine ih (P:=duo a c P x y) _ (eq ▸ dec) (by omega) (by omega) ce (fun z h => bnd z h.1.1)
      ⟨⟨zero,by unfold D; omega⟩,by unfold D; omega⟩ ?_ rfl
    exact fun z w v => ⟨⟨mid _ w v.1.1,by unfold D; omega⟩,by unfold D; omega⟩

end
end Layers.Ray
