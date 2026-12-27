import EvenMark
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

theorem Core.markQ (g : Grid a c k d) (s : Core a c k d t P)
    (lo : 1≤j) (hi : j<t) (allow : t+1=k → j+1≠t) :
    early a c (cut a c P (3*a+j)) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par; have := s.range; have := s.form
  have ok : t+1≠k ∨ j+1≠t := by by_cases h : t+1=k; exact .inr (allow h); exact .inl h
  have p (i) (u : i≤k) : pre a (cut a c P (3*a+j)) i=pre a P i := by
    apply popEq; intro z r v
    exact and_iff_left (by unfold D; omega)
  by_cases l : j+1<t ∨ t=k
  · let v := max c (j+1+(j+1)%2)
    have hv : v≤t ∧ v%2=0 ∧ c≤v ∧ j<v ∧ v<j+c := by unfold v; omega
    apply earlyLate g (s.front.cutAt (by omega)) (i:=v) (by omega) (by omega)
    · rw [p _ (by omega),Core.preLo g s (by omega)]
      exact hv.2.1
    have h := noOne (l:=3*a+v+1-c) (u:=3*a+v) (x:=3*a+j) (P:=cut a c P (3*a+j))
      (by omega) (by omega) (by
        intro z m n
        unfold cut D
        rw [and_iff_right (Core.full s (by omega) (by omega) (by intro; omega))]
        omega)
    unfold win; omega
  apply earlyLate g (s.front.cutAt (by omega)) (i:=t+2) (by omega) (by omega)
  · rw [p _ (by omega)]
    have := Core.preHi (i:=t+2) g s (by omega) (by omega)
    omega
  unfold win
  rw [truncate (v:=3*a+j) (by
    intro z m n
    unfold cut D
    rw [s.lower (by omega) (by omega) (by intro; omega)]
    omega)]
  omega

theorem Core.available (g : Grid a c k d) (s : Core a c k d t P)
    (w : goodAt a c off P x) :
    reserve a k t x ∨ strip a c t x ∨
      (t=k ∧ ∃ j, d≤j ∧ j<k ∧ j%2=1 ∧ x=2*a+j) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par; have := s.range; have := s.form
  have w2 : 2*a≤x := Nat.le_of_not_gt fun h => Core.quiet g s ⟨x,h,w⟩
  by_cases e : 3*a+k≤x
  · exact .inr (.inl (s.above x e w.1))
  by_cases u : 3*a≤x
  · have xh := (s.next x u (by omega)).mp w.1
    by_cases free : reserve a k t x
    · exact .inl free
    unfold reserve X Y Z at free
    obtain ⟨j,rfl⟩ : ∃ j, x=3*a+j := ⟨x-3*a,by omega⟩
    exact False.elim (exclude (Core.markQ (j:=j) g s (by omega) (by omega)
      (by intro; omega)) w)
  obtain ⟨r,rfl⟩ : ∃ r, x=2*a+r := ⟨x-2*a,by omega⟩
  have h := ((s.row _ w2 (by omega)).mp w.1).1
  by_cases h1 : r=k
  · exact .inl (.inl (by unfold X; omega))
  by_cases h2 : k<r
  · exact False.elim (exclude (Core.markB g s h2 (by omega)) w)
  by_cases h3 : t<k ∨ r%2=0 ∨ r<d
  · exact False.elim (exclude (Core.markA g s (by omega) (by omega) h3) w)
  exact .inr (.inr ⟨by omega,r,by omega,by omega,by omega,rfl⟩)

end
end EvenBase
