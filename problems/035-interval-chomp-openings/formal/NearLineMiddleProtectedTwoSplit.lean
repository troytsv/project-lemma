import NearLineMiddleProtectedTwoLaw
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Split (a c : Nat) (P : Board) (t : Nat) :=
  (∀ i, Left a c P i → i<t) ∧ (∀ i, Right a c P i → t≤i)

theorem splitValid (s : Size a c) (p : First a c P b) (e : above a P%2≠b%2)
    (g : L a c P%2=1) (h : F a c P%2=1)
    (u : (∃ t, Split a c P t) ∨ Twin a c P b) : Valid a c P := by
  by_cases o : b%2=1
  · exact oddMin (by omega) (by rw [counts s];omega) p o
  refine .inr ⟨by omega,g,h,?_,b,p,by omega,?_⟩
  · intro i d v lo
    rcases u with ⟨t,m,n⟩|⟨l,r,y⟩
    · by_cases k : t≤i
      · rw [tAll v (fun x z=>by have := m _ z;omega)] at lo;omega
      rw [vAll s (fun x z=>by have := n _ z;omega)];omega
    by_cases j : b<i
    · rw [tAll v (fun x z=>by have := p.mem.uniq s l z;omega)] at lo;omega
    rw [vAll s (fun x z=>by have := y.uniq s r z;omega)];omega
  intro y r
  rcases u with ⟨t,m,n⟩|⟨l,k,w⟩
  · have := m _ p.mem;have := n _ r;omega
  exact .inr ⟨(w.uniq s k r).symm,l⟩

theorem splitShot (s : Size a c) (p : First a c P b) (e : above a P%2=b%2)
    (d : 0<t) (v : t≤k a c) (w : P (a+t))
    (g : T a P t%2=1) (h : V a c P t%2=1) : Reach a c P := by
  have u := clip s d v w
  obtain ⟨m,n,_⟩:=u.counts' s
  obtain ⟨i,j⟩ := leftMin (show L a c (cut a c P (a+t))≠0 by omega)
  have := (u.first j).unique p;have := u.b
  exact ⟨a+t,by omega,w,splitValid s j (by omega) (by omega) (by omega)
    (.inl ⟨t,fun _ z=>((u.left _).mp z).2,fun _ z=>((u.right _).mp z).2⟩)⟩

theorem clearShot (s : Size a c) (e : above a P%2=1) (d : 0<t) (v : t≤k a c) (w : P (a+t))
    (g : T a P t%2=0) (h : V a c P t%2=0) : Reach a c P := by
  have u := clip s d v w
  obtain ⟨m,n,_⟩:=u.counts' s
  have := u.b
  refine ⟨a+t,by omega,w,bothEven s (by omega) (by omega) (by omega) ?_⟩
  intro i l r o
  by_cases k : t≤i
  · rw [tAll r (fun x z=>by have := ((u.left _).mp z).2;omega)] at o;omega
  rw [vAll s (fun x z=>by have := ((u.right _).mp z).2;omega)];omega

theorem missing (s : Size a c) (f : Rows a c P) (none : ¬P (a+t)) (v : t≤k a c) :
    Split a c P t := by
  have := s.width;have := s.offset
  constructor
  · intro i p;have := p.1;apply Classical.byContradiction
    intro m;exact none (forced s f.toFrame p.2 (by omega) (f.bound _ p.2) (by omega) (by omega))
  intro i p;have := p.1;apply Classical.byContradiction
  intro m;exact none (forced s f.toFrame p.2 (by omega) (f.bound _ p.2) (by omega) (by omega))

#print axioms splitShot
#print axioms clearShot
end
end NearPass.Two
