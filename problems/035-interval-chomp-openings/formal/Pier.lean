import ShelfMoves
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {e : Nat}

def nearEnd (a r m : Nat) (P : Board) :=
  T a P (a-1) ∨ ∃ f, f≤m ∧ f%2=1 ∧ ∀ j, j<m → (T a P (r+j) ↔ j<f)

structure Pier (a c r m e : Nat) (P : Board) : Prop extends Shelf a c r m P where
  big : 6≤m
  first : e≤1
  par : totalB a P%2=0
  rest : ∀ i, i≤r+1 → (T a P i ↔ i≠e)
  row : ∀ i, i<r → (top a P i ↔ i=0 ∧ e=1)
  terminal : nearEnd a r m P
  evenH : above a r P%2=0

theorem Pier.trim (s : Pier a c r m e P) : Deck a c r m (tuck a r P) := by
  have t : totalB a (tuck a r P)=totalB a P := popEq (fun i _ u => tuckB _ u)
  exact ⟨s.base,by rw [t,s.par]⟩

theorem Pier.get (s : Pier a c r m e P) (u : i≤r+1) (d : i≠e) :
    T a (tuck a r P) i := by
  have := s.length; have := s.size
  exact (tuckB _ (by omega)).mpr ((s.rest _ u).mpr d)

theorem Pier.left (s : Pier a c r m e P) (u : e<x) (v : x≤r+2) :
    Layers.left a (tuck a r P) x+1=x := by
  have := s.length; have := s.size
  have g := tally (Nat.zero_le x) [e] (by simp) (P:=T a (tuck a r P)) (by
    intro i _ d; rw [tuckB _ (by omega),s.rest _ (by omega)]; simp)
  simpa only [Layers.left,missing,inBand,ite_eq_left (show 0≤e ∧ e<x by omega),Nat.add_zero,Nat.sub_zero] using g

theorem Pier.second (s : Pier a c r m e P) :
    right a r (tuck a r P) 1%2=0 ∧ right a r (tuck a r P) 2%2=1 := by
  have := s.length; have := s.away; have := s.size; have := s.first; have := s.even
  have k := s.trim.par
  have z := s.left (x:=r+1) (by omega) (by omega)
  have w := s.left (x:=r+2) (by omega) (by omega)
  have p : ∀ y, r+y≤a → totalB a (tuck a r P)=
      Layers.left a (tuck a r P) (r+y)+right a r (tuck a r P) y :=
    fun _ v => Gap.add _ (by omega) v
  have := p 1 (by omega); have := p 2 (by omega)
  omega

theorem Pier.lowTop (s : Pier a c r m e P) (i) :
    top a (tuck a r P) i ↔ i=0 ∧ e=1 := by
  rw [tuckTop]
  by_cases u : i<r
  · rw [s.row i u,and_iff_left u]
  have := s.pos
  exact iff_of_false (fun k => u k.2) (by intro k; omega)

theorem Pier.central (s : Pier a c r m e P) :
    centers a m r (tuck a r P)=m := by
  have := s.size; have := s.first; have := s.away
  rw [centers,popfull (fun _ l u => s.get (by omega) (by omega))]
  omega

theorem Pier.space (s : Pier a c r m e P) (v : i<a) (u : j<a)
    (p : T a (tuck a r P) i) (q : T a (tuck a r P) j) (d : i≠j) :
    room a m r (drop2 a c (tuck a r P) i j) := by
  have := s.big; have g := s.central
  have z := popDiff (l:=m) (c:=c) s.wide v u p q d
  unfold centers at g; unfold room drop2
  unfold inBand at z; split at z <;> split at z <;> omega

theorem Pier.lone (s : Pier a c r m e P) (k : e=1) :
    Lone a c r m 2 (tuck a r P) := by
  have := s.size; have := s.away
  refine ⟨s.trim,fun i => by rw [s.lowTop,and_iff_left k],s.get (by omega) (by omega),
    by omega,⟨by have := s.left (x:=2) (by omega) (by omega); omega,s.second.2⟩,?_,?_⟩
  · rw [s.central]
    have := popLe (l:=2) (u:=m) (P:=T a (tuck a r P))
    omega
  refine ⟨2,by omega,by omega,.inl rfl,fun i l h => ?_⟩
  rw [tuckB _ (by have := s.rd; omega),s.rest i (by omega)]; omega

theorem Pier.bare (σ : Pass a c) (s : Pier a c r m e P) (k : e=0) :
    Loss a c σ.J (tuck a r P) := by
  have := s.size; have := s.length; have := s.away
  have n : endRow a (tuck a r P) := by intro i p; have := (s.lowTop i).mp p; omega
  have c0 := s.central
  apply σ.foot s.trim n (by unfold centers at c0; unfold room; omega)
  apply s.trim.oddMin n
  intro j p
  have := p.le (s.get (i:=1) (by omega) (by omega))
  have := (s.rest j (by omega)).mp p.2.1.1
  omega

theorem Pier.floorMove (σ : Pass a c) (s : Pier a c r m e P) (k : x<a) : failed a c σ.J P x := by
  have := s.first; have := s.big; have := s.em; have := s.away
  by_cases h : x≤r
  · apply s.lose σ h
    by_cases z : e=0
    · exact s.bare σ z
    exact Layers.lone σ (s.lone (by omega))
  exact s.late σ (by omega) k (j:=m-1) (by omega) (by omega)
    (by have := s.left (x:=m-1) (by omega) (by omega); omega)
end
end Layers
