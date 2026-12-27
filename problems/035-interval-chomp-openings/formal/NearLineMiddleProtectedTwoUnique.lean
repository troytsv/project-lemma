import NearLineMiddleProtectedTwoSets
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Left.only (p : Left a c P b) (h : ∀ i, Left a c P i → i=b) : L a c P=1 := by
  exact popSingle (by omega) (by have := p.1;omega) p.2 (by
    intro z l r q;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;have := h i ⟨by omega,q⟩;omega)

theorem Right.only (s : Size a c) (p : Right a c P b) (h : ∀ i, Right a c P i → i=b) :
    F a c P=1 := by
  have := s.width;have := s.offset
  exact popSingle (by omega) (by have := p.1;unfold k;omega) p.2 (by
    intro z l r q;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;have := h i ⟨by unfold k at *;omega,q⟩;omega)

theorem Left.uniq (s : Size a c) (p : Left a c P b) (h : L a c P=1) (q : Left a c P i) : i=b := by
  have := s.offset; have := s.width
  have e := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+k a c)
    (by unfold k;omega) (by omega) (by have := p.1;omega) p.2
  have := q.1;unfold L at h
  exact Classical.byContradiction fun m=>popVoid (show pop (cut a c P (2*a+b)) (2*a) (2*a+k a c)=0
    by omega) (by omega) (by omega) (survives q.2 (by omega) (by unfold k at *;omega))

theorem Right.uniq (s : Size a c) (p : Right a c P b) (h : F a c P=1)
    (q : Right a c P i) : i=b := by
  have := s.width;have := s.offset
  have e := dPop (a:=a) (c:=c) (l:=2*a+k a c) (r:=3*a)
    (by omega) (by omega) (by have := p.1;unfold k;omega) p.2
  have := q.1;unfold F at h
  exact Classical.byContradiction fun m=>popVoid (show pop (cut a c P (2*a+k a c+b)) (2*a+k a c) (3*a)=0
    by omega) (by omega) (by unfold k;omega) (survives q.2 (by omega) (by omega))

theorem excl (s : Size a c) (p : First a c P b) (d : Avoid a c P 1) (w : ¬Twin a c P b)
    (v : L a c P%2=1) (u : F a c P%2=1)
    (g : ∀ i, Right a c P i → b<i ∨ (b=i ∧ L a c P=1)) : False := by
  have := s.width;have := s.offset;have := p.mem.1
  by_cases m : Right a c P b
  · have e : L a c P=1 := by have := g b m;omega
    obtain ⟨z,q,j⟩ := rightMax s (P:=P) (by omega)
    by_cases l : z=b
    · exact w ⟨e,m.only s (by intro i h;have := g i h;have := j i h;omega),m⟩
    have := j b m; have := q.1
    have a' : V a c P z=1 := popSingle (by omega) (by unfold k;omega) q.2 (by
      intro x h r n; obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k a c≤x)
      have := j i ⟨by unfold k at *;omega,n⟩;omega)
    exact d z (by omega) (by unfold k;omega)
      (by rw [tAll (c:=c) (by unfold k;omega) (by intro i h;have := p.mem.uniq s e h;omega),e]) (by rw [a'])
  have a' : T a P (b+1)=1 := popSingle (by omega) (by omega) p.mem.2 (by
    intro x h r n;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h;have := p.least i ⟨by omega,n⟩;omega)
  apply d (b+1) (by omega) (by omega) (by rw [a'])
  rw [vAll s (by intro i h;rcases g i h with l|⟨rfl,_⟩;omega;exact False.elim (m h))]
  exact u

#print axioms excl
end
end NearPass.Two
