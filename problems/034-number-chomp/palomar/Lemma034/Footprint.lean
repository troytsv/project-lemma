module

public import Lemma034.FanRows

@[expose] public section

/- The positive board has x−1 points. Counts taken in the half-open interval [0,N). -/

namespace Chomp.Fan
open Numbers Series Exchange Box

variable {S U V : Pool} {m b x y z a d j f n k N : Nat}

theorem translated (g : Numerical S m) (u : S x) (d : Nat) :
    num (x+d) (fun y => S y ∧ above S x y)=num d S := by
  apply Nat.le_antisymm
  · apply Box.inject (fun i j => x+j=i)
    · rintro i p ⟨_,j,q,r⟩
      exact ⟨j,by omega,q,r.symm⟩
    · intro j _ _ i _ _ h k _ _ t
      omega
  apply Box.inject (fun i j => x+i=j)
  · intro i p h
    exact ⟨x+i,by omega,⟨g.add u h,i,h,rfl⟩,rfl⟩
  · intro j _ _ i _ _ h k _ _ t
    omega

theorem safe_count (g : Numerical S m) (w : Tail S f) (p : safe S x) :
    num (x+f+1) (safe (apery S x))+1=x := by
  have eq (j : Nat) : num (j+f+1) S = num (f+1) S+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := w (j+f+1) (by omega)
      change tot (j.succ+f+1) (fun i => Box.one (S i)) = _
      rw [show j.succ+f+1=(j+f+1)+1 by omega,tot,hit h]
      change num (j+f+1) S+1=_
      omega
  have k := splitNum (x+f+1) S (above S x)
  have t := translated g p.1 (f+1)
  rw [← Nat.add_assoc] at t
  rw [t,eq x] at k
  have zero : apery S x 0 := ⟨g.zero,by
    rintro ⟨u,_,e⟩
    have := p.2
    omega⟩
  have t' := take_one (V:=safe (apery S x)) (show 0<x+f+1 by omega) zero (fun _ _ => Iff.rfl)
  change num (f+1) S+num (x+f+1) (apery S x)=_ at k
  omega

theorem atom_m (g : Numerical S m) : Atom S m := by
  refine ⟨g.basic,?_⟩
  intro u v p _ eq
  by_cases e : u=0
  · exact .inl e
  have := g.least ⟨p,e⟩
  omega

theorem live_atom (a : Atom S y) (v : safe S x) (p : y≠x) : safe (apery S x) y :=
  ⟨⟨a.1.1,fun h => p (under a v h)⟩,a.1.2⟩

end Chomp.Fan
