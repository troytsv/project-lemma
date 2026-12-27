import NearLineMiddleHallNear
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


def Split (a c b : Nat) (P : Board) :=
  ∀ z, P z → 2*a≤z → z=2*a+b ∨ 2*a+k a c+b≤z

def Single (a c b : Nat) (P : Board) :=
  Even a c P ∧ P (2*a+b) ∧ Split a c b P

theorem spare (s : Size a c) (u : Rows a c P) (o : above a P%2=1)
    (h : b<k a c) (od : b%2=1) (p : P (2*a+b)) (q : P z)
    (l : 2*a+k a c+b≤z) :
    ∃ x, P x ∧ a+b<x ∧ x<2*a ∧ (x+a+k a c≤z ∨ z<x+a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  have r := u.bound _ q
  let j := z-a+1-k a c
  have j1 : a+b+1≤j := by unfold j; omega
  have j2 : j≤z-a+1 := by unfold j; omega
  have j3 : z-a+1≤2*a := by omega
  apply Classical.byContradiction; intro no
  have n : pop P a (a+b+1) = a+b+1-a := by
    apply popfull; intro i v w
    rw [show i=a+(i-a) by omega]
    exact forced s u.toFrame p (by omega) (u.bound _ p) (by omega) (by omega)
  have m : pop P j (z-a+1) = k a c := by
    rw [popfull]
    · unfold j; omega
    intro i v w
    rw [show i=a+(i-a) by omega]
    apply forced s u.toFrame q (by omega) r (by omega)
    unfold j at v; omega
  have x1 : pop P (a+b+1) j=0 := by
    apply pop0; intro i v w d
    exact no ⟨i,d,by omega,by omega,.inl (by unfold j at w; omega)⟩
  have x2 : pop P (z-a+1) (2*a)=0 := by
    apply pop0; intro i v w d
    exact no ⟨i,d,by omega,w,.inr (by omega)⟩
  unfold above at o
  rw [Gap.add _ (j:=a+b+1) (by omega) (by omega),
      Gap.add _ (l:=a+b+1) j1 (by omega),Gap.add _ (l:=j) j2 j3,
      n,m,x1,x2] at o
  unfold k at o; omega

theorem splitLoss (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Rows a c P) (o : above a P%2=1) (h : b<k a c) (od : b%2=1)
    (p : P (2*a+b)) (g : Split a c b P) : Answer a c (Single a c b) P := by
  have := s.width; have := s.offset
  by_cases j : F a c P=0
  · left
    apply nearOdd s ll hl u.toFrame o u.gap
    intro z q
    exact Nat.lt_of_not_ge (fun l => popVoid j l (u.bound z q) q)
  obtain ⟨z,l,r,q,mx⟩ := maxPoint j
  have lb : 2*a+k a c+b≤z := (g z q (by omega)).resolve_left (by omega)
  obtain ⟨x,px,xl,xr,cond⟩ : ∃ x, P x ∧ a+b<x ∧ x<2*a ∧
      cut a c P x z ∧ (∀ w, 2*a+k a c≤w → w<z → ¬cut a c P x w) := by
    by_cases m : pop P (2*a+k a c) z=0
    · obtain ⟨x,px,xl,xr,ok⟩ := spare s u o h od p q lb
      exact ⟨x,px,xl,xr,((bMove s (by omega) xr (by omega) r)).mpr ⟨q,Or.symm ok⟩,
        fun _ v w t => popVoid m v w t.1⟩
    obtain ⟨y,v,w,d,last⟩ := maxPoint m
    have k0 : 2*a+k a c+b≤y := (g y d (by omega)).resolve_left (by omega)
    let x := y-a+1-k a c
    have xl : a+b<x := by unfold x; omega
    have xr : x<2*a := by unfold x; omega
    have px : P x := by
      rw [show x=a+(x-a) by omega]
      apply forced s u.toFrame d (by omega) (by omega)
      · unfold x; omega
      unfold x; omega
    refine ⟨x,px,xl,xr,(bMove s (by omega) xr (by omega) r).mpr
      ⟨q,.inr (by unfold x; omega)⟩,?_⟩
    intro i l' r' pi
    have t := ((bMove s (by omega) xr (by omega) (by omega)).mp pi).2
    apply last i _ r' pi.1
    unfold x at t; unfold k at t l'; omega
  obtain ⟨qz,none⟩ := cond
  have rr := u.keep (x:=x) (by omega)
  have n : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) xr px
  have low : cut a c P x (2*a+b) :=
    (bMove s (by omega) xr (by omega) (u.bound _ p)).mpr ⟨p,.inl (by omega)⟩
  have g' : Split a c b (cut a c P x) := fun _ t => g _ t.1
  have low1 : L a c (cut a c P x)=1 :=
    popSingle (by omega) (by omega) low (fun i v w pi => (g' i pi v).resolve_right (by omega))
  have far1 : F a c (cut a c P x)=1 := by
    apply popSingle l r qz
    intro i v w t
    by_cases v' : i<z
    · exact False.elim (none i v v' t)
    by_cases w' : z<i
    · exact False.elim (mx i w' w t.1)
    omega
  exact .inr ⟨_,px,⟨rr,by omega,by rw [counts s,low1,far1]⟩,low,g'⟩

#print axioms splitLoss

end
end NearPass.Hall
