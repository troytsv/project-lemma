import RookOdd
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Rook.lowCase (σ : Pass a c) (s : Rook a c r m t P) (l : 0<y) (u : y<t) :
    failed a c σ.J P (a+y) := by
  have := s.last; have := s.length; have := s.away
  by_cases d : y%2=1
  · have q := s.lace l (by omega) (j:=m) (by omega) (by omega) (by omega)
    exact reply ((topMove (by omega : y<a) (by omega : m<a)).mpr
      ⟨s.lowB (by omega),by omega⟩) (q.oddCase σ d (by omega) (by omega))
  rcases s.last with h|h
  · have q := s.lace l (by omega) (j:=r+(y-1)) (by omega) (by omega) (by omega)
    have b := (s.atB (i:=r+(y-1)) (by omega)).mpr ⟨by omega,by omega⟩
    exact reply ((topMove (by omega : y<a) (by omega)).mpr ⟨b,by omega⟩)
      (q.evenCase σ (by omega) h (by omega))
  exact s.evenLow σ h u l (by omega)

theorem Rook.highCase (σ : Pass a c) (s : Rook a c r m t P) (l : 0<x) (u : x+4≤m) :
    failed a c σ.J P (a+(r+x)) := by
  have := s.last; have := s.length; have := s.away; have := s.em
  have g : r+x<a := by omega
  rcases s.last with h|h
  · let b := x+x%2
    have k : 1≤b ∧ b≤m-4 ∧ b%2=0 ∧ x≤b ∧ b≤x+1 := by unfold b; omega
    have q := s.lace (y:=b) (by omega) (by omega) (j:=r+x) (by omega) (by omega) (by omega)
    apply reply ((topMove g (by omega : b<a)).mpr ⟨s.lowB (by omega),by omega⟩)
    rw [swap]; exact q.evenCase σ k.2.2.1 h (by omega)
  have q := s.lace (y:=t) (by omega) (by omega) (j:=r+x) (by omega) (by omega) (by omega)
  apply reply ((topMove g (by omega : t<a)).mpr ⟨s.lowB (by omega),by omega⟩)
  rw [swap]; exact q.oddCase σ (by omega) (by omega) (by omega)

theorem Rook.moveB (σ : Pass a c) (s : Rook a c r m t P) (l : i<a) (p : T a P i) :
    failed a c σ.J P (a+i) := by
  have := s.last; have := s.length; have := s.away; have := s.big
  by_cases z : i=0
  · subst i
    apply reply ((topMove s.posA (by omega : m<a)).mpr ⟨s.lowB (by omega),by omega⟩)
    rw [swap]; exact s.zero σ (by omega) (by omega)
  by_cases k : i<t
  · exact s.lowCase σ (by omega) k
  by_cases v : i≤r
  · exact reply ((topMove l s.posA).mpr ⟨s.lowB (by omega),by omega⟩) (s.zero σ (by omega) v)
  by_cases w : i+4≤a
  · obtain ⟨x,rfl⟩ : ∃ x, i=r+x := ⟨i-r,by omega⟩
    exact s.highCase σ (by omega) (by omega)
  have d := (s.atB l).mp p
  have n : reserveB r m t i := by unfold reserveB; omega
  by_cases e : above a r P%2=0
  · exact s.evenSpare σ n p e
  exact s.oddSpare σ n p (by omega)

theorem rook (σ : Pass a c) (s : Rook a c r m t P) : Loss a c σ.J P := by
  refine σ.steps (F:=Rook a c r m t) s (fun _ q => σ.intact q.toParams q.floor) (n:=3*a) (fun _ q => q.bound) ?_
  intro Q z x p ih
  by_cases k : x<a
  · exact z.moveA σ k
  by_cases k : x<2*a
  · obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    exact z.moveB σ (by omega) p
  obtain ⟨i,rfl⟩ : ∃ i, x=2*a+i := ⟨x-2*a,by omega⟩
  exact z.moveC σ p ih
#print axioms rook
end
end Layers
