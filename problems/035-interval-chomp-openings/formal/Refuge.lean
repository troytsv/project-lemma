import DoubleGuard
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

def routes (a r m : Nat) (P : Board) : Prop :=
  (∃ i, 3≤i ∧ i<edge r m ∧ left a P i%2=0) ∧
  (∃ i, m-1≤i ∧ i≤r ∧ left a P i%2=0)

def refuge (a r m : Nat) (P : Board) : Prop :=
  ¬alarm a r P ∧ ((high a r P%2=0 ∧ safe a r P) ∨ routes a r m P)

theorem Veil.far (s : Veil a c r m J) (f : Base a c r m P)
    (n : endRow a P) (e : refuge a r m P) (d : r<x) (u : x<a) :
    failed a c J P x := by
  have := s.coord; have := s.length; have := s.away
  have z : ∀ j, top a P j → j<m := fun j p => False.elim (n j p)
  rcases e.2 with ⟨g,t⟩|⟨⟨i,l,b,w⟩,⟨j,q,k,p⟩⟩
  · by_cases h : pop (T a P) r x%2=0
    · exact s.rightSide f d u h
    have v : right a r P (x-r)%2=1 := by
      have v := Gap.add (T a P) (j:=x) (l:=r) (r:=a) (by omega) (by omega)
      unfold right; rw [show r+(x-r)=x by omega]
      unfold high at g; omega
    have m := t (x-r) (by omega); unfold pair at m
    exact s.late f d u (j:=x-r) (by omega) (by omega) (by omega)
      (.inr z) (.inl (by omega))
  by_cases y : x=r+2 ∨ x=r+3
  · exact s.late f d u (j:=i) (by omega) (by omega) w (.inr z) (.inl b)
  exact s.late f d u k (by omega) p (.inr z) (by omega)

theorem Veil.core (s : Veil a c r m J) (p : T a P j) (d : m≤j) (k : j+1<edge r m) :
    routes a r m P := by
  have := s.large; have := s.coord
  by_cases h : left a P j%2=0
  · exact ⟨⟨j,by omega,by omega,h⟩,⟨j,by omega,by omega,h⟩⟩
  have q : left a P (j+1) = left a P j+1 := by
    rw [left,pop,ite_eq_left (Nat.zero_le j),bit1 p]; rfl
  exact ⟨⟨j+1,by omega,by omega,by omega⟩,⟨j+1,by omega,by omega,by omega⟩⟩

theorem shelter (s : safe a r P) : ¬alarm a r P :=
  fun ⟨x,_,d,h,_⟩ => s x d h

theorem oddHead (d : first a r P b) (h : b%2=1) : ¬alarm a r P := by
  rintro ⟨x,j,_,_,q,t⟩
  have := d.le q.2.1; have := q.le d.2.1; omega

theorem Veil.noSmall (s : Veil a c r m J) (z : ∀ i, i<m → ¬T a P i) :
    refuge a r m P := by
  have := s.coord; have := s.large
  have t : safe a r P := by
    intro x l g
    obtain ⟨_,v⟩ := pair.ext s.toParams l g
    have q : left a P x=0 := pop0 fun i _ u => z i (by omega)
    have := g.1; omega
  have e : left a P m=0 := pop0 fun i _ u => z i u
  exact ⟨shelter t,.inr ⟨⟨m,by omega,by omega,by omega⟩,
    ⟨m,by omega,by omega,by omega⟩⟩⟩

end
end Layers
