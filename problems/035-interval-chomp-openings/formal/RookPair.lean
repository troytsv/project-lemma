import RookSpare
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
structure Lace (a c r m t y j : Nat) (P : Board) : Prop extends Book a c r m [y,j,a-1,r+t] P where
  big : 6≤m
  last : t+2=m ∨ t+3=m
  l : 1≤y
  u : y≤m-3
  k : m≤j
  v : j≤r+y
  row : ∀ i, top a P i ↔ i<y

theorem Rook.lace (s : Rook a c r m t P) (l : 1≤y) (u : y≤m-3)
    (k : m≤j) (v : j≤r+y) (b : j<r+t) :
    Lace a c r m t y j (drop2 a c P y j) := by
  have := s.big; have := s.last; have := s.away; have := s.length
  have y1 : y<a := by omega
  have j1 : j<a := by omega
  have b1 := (s.atB j1).mpr ⟨by omega,by omega⟩
  have n (i) : top a (drop2 a c P y j) i ↔ i<y := by
    rw [s.onPair y1 j1]
    refine ⟨fun g => ?_, fun g => ⟨(s.bottom i (by omega)).mpr (.inl (by omega)),by omega⟩⟩
    have := s.topLt g.1; omega
  have f := s.more y1 j1 (s.lowB (by omega)) b1 (by omega)
  exact ⟨f.low (fun i h => by have := (n i).mp h; omega),s.big,s.last,l,u,k,v,n⟩

theorem Lace.bits (s : Lace a c r m t y j P) (p : 0<x) (g : x<m) :
    left a P x+(if y<x then 1 else 0)=x ∧
    right a r P x+1+(if x≤t then 1 else 0)+(if r+x≤j then 1 else 0)=m-x := by
  have := s.big; have := s.last; have := s.away; have := s.length; have := s.k
  have := s.l; have := s.u; have := s.v
  have h := s.left (x:=x) (by omega)
  have f := s.right (x:=x) (by omega)
  simp only [missing,inBand,Nat.add_zero] at h f
  rw [ite_eq_right (show ¬(0≤j ∧ j<x) by omega),
      ite_eq_right (show ¬(0≤a-1 ∧ a-1<x) by omega),
      ite_eq_right (show ¬(0≤r+t ∧ r+t<x) by omega)] at h
  rw [ite_eq_right (show ¬(r+x≤y ∧ y<a) by omega),
      ite_eq_left (show r+x≤a-1 ∧ a-1<a by omega)] at f
  constructor
  · split at h <;> split <;> omega
  split at f <;> split at f <;> split <;> split <;> omega

theorem Lace.topCount (s : Lace a c r m t y j P) (x) :
    pop (top a P) 0 x=min x y := by
  rw [Gap.add _ (j:=min x y) (by omega) (by omega),
    popfull (l:=0) (r:=min x y) (P:=top a P) (fun i _ h => (s.row i).mpr (by omega)),
    pop0 (l:=min x y) (r:=x) (by intro i l h p; have := (s.row i).mp p; omega)]
  omega

theorem Lace.evenCase (σ : Pass a c) (s : Lace a c r m t y j P) (h : y%2=0)
    (v : t+2=m) (k : r+y≤j+1) : Loss a c σ.J P := by
  have := s.big; have := s.last; have := s.away; have := s.length; have := s.k
  have := s.l; have := s.u; have := s.v; have := s.em
  apply s.fourFlat σ s.big rfl (fun i h => by have := (s.row i).mp h; omega)
    ((s.list 0 (by omega)).mpr (by simp; omega)) ((s.list 1 (by omega)).mpr (by simp; omega))
  · intro x l p
    obtain ⟨u1,u2⟩ := pair.ext s.toParams l p
    obtain ⟨n,e⟩ := s.bits u1 u2
    obtain ⟨x1,x2⟩ := p
    split at n <;> split at e <;> split at e <;> omega
  rw [num,s.topCount]; omega
end
end Layers
