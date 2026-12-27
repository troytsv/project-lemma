import CrestPassFifthMate
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000


theorem paritySplit {l t r : Nat} (p : P x) (u : l≤x) (v : x<r)
    (a' : l≤t) (b' : t≤r) (g : pop P l r % 2 = 0) (h : pop P t r % 2 = 0) :
    ∃ y, l≤y ∧ y<r ∧ P y ∧ x≠y ∧ (x<t ↔ y<t) := by
  rw [Rim.popAdd _ a' b'] at g
  by_cases w : x<t
  · obtain ⟨y,f,j,q,d⟩:=popOther u w p (by omega)
    exact ⟨_,f,by omega,q,d.symm,by omega⟩
  obtain ⟨y,f,j,q,d⟩:=popOther (by omega : t≤x) v p h
  exact ⟨_,by omega,j,q,d.symm,by omega⟩

theorem Flag.pair (s : Size a c k m) (h : Desk a c 1 P) (f : Flag a k P)
    (u : 4*a+3≤x) (p : P x) :
    ∃ y, 4*a+3≤y ∧ P y ∧ x≠y ∧ Flag a k (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide;have :=h.stop _ p
  obtain ⟨t,l,r,h'⟩ : ∃ t, 4*a+k+3≤t ∧ t≤4*a+k+4 ∧ pop P t (5*a)%2=0 := by
    by_cases d : pop P (4*a+k+3) (5*a)%2=0
    · exact ⟨_,by omega,by omega,d⟩
    have q:=f.resolve_right d
    rw [Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),
      popSingle (by omega) (by omega) q (by intro i z w _;omega)] at d
    exact ⟨4*a+k+4,by omega,by omega,by omega⟩
  obtain ⟨y,v,j,q,d,z⟩:=paritySplit p u (h.stop _ p) (by omega) (by omega) h.even h'
  refine ⟨_,v,q,d,?_⟩
  have w : pop (duo a c P x y) t (5*a)%2=0 := by
    by_cases g : x<t
    · rw [popEq (Q:=P) (by
        intro i l r; rw [duo_eq]; apply and_iff_left;unfold Gone D;omega)]
      exact h'
    have :=dropTwo (a:=a) (c:=c) (l:=t) (b:=5*a) p q d
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases b : duo a c P x y (4*a+k+3)
  · exact .inl b
  right
  rw [Rim.popAdd _ l (by omega),pop0 (by intro z a' b' g;exact b ((show z=4*a+k+3 by omega) ▸ g))]
  omega

#print axioms Flag.pair

end
end Screen.DuoPass.FifthHigh
