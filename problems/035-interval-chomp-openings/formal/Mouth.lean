import PierEnd
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
structure Mouth (a c r m t : Nat) (P : Board) : Prop extends Params a c r m where
  big : 6≤m
  front : Ready a c m P
  empty : ∀ i, m-1≤i → i<r → ¬top a P i
  near : m-3≤t
  last : t<m

theorem Mouth.ready (s : Mouth a c r m t P) (u : i<a) (d : i≠r+t) :
    Stock a c r m [i,r+t] (drop2 a c P i (r+t)) := by
  have := s.length; have := s.last; have := s.away
  refine stocked s.toParams s.front u (by omega) d ?_
  intro x q
  exact noFourth s.toParams s.front s.last (s.empty _ (Nat.le_refl _) (by omega)) ⟨q.1.1,q.2⟩

theorem Mouth.onPair (s : Mouth a c r m t P) (u : i<a) (d : i≠r+t) (k) :
    top a (drop2 a c P i (r+t)) k ↔ top a P k ∧ (k<i ∨ i+r≤k) ∧ k<r+t := by
  have := s.length; have := s.last; have := s.away; have := s.cm
  refine ⟨fun p => ⟨p.1.1,?_⟩,fun p => ⟨⟨p.1,?_⟩,?_⟩⟩
  · have := (s.ready u d).topLt (i:=k) p
    have := p.1.2; have := p.2; unfold D at *; omega
  all_goals have := p.2; unfold D; omega

def sky (a r t : Nat) (P : Board) := pop (top a P) r (r+t)

theorem Mouth.small (σ : Pass a c) (s : Mouth a c r m t P) (g : i≤1)
    (w : above a r (drop2 a c P i (r+t))%2=0) :
    failed a c σ.J P (a+(r+t)) := by
  have := s.length; have := s.away; have := s.near; have := s.big; have := s.last
  have b : i<a := by omega
  have d : i≠r+t := by omega
  have f := s.ready b d
  refine played.snd (i:=i) ?_ s.toParams s.front b (by omega) d
  refine pier σ ⟨f.toShelf,s.big,g,f.par,?_,?_,?_,w⟩
  · intro j l
    rw [f.list _ (by omega)]; simp; omega
  · intro j l
    rw [s.onPair b d]
    have p : top a P 0 := s.front.get (by omega)
    refine ⟨fun k => by omega,?_⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨p,.inl (by omega),by omega⟩
  by_cases l : t=m-1
  · refine .inr ⟨t,by omega,by have := s.em; omega,?_⟩
    intro j h; rw [f.list _ (by omega)]; simp; omega
  exact .inl (by rw [f.list _ (by omega)]; simp; omega)

theorem Mouth.high (s : Mouth a c r m t P) (g : i≤1) :
    above a r (drop2 a c P i (r+t))=pop (top a P) (r+i) (r+t) := by
  have := s.length; have := s.away; have := s.near; have := s.big; have := s.last
  unfold above
  rw [Gap.add _ (j:=r+t) (by omega) (by omega),
      Gap.add _ (l:=r) (j:=r+i) (r:=r+t) (by omega) (by omega),
      pop0 (l:=r+t) (r:=a) (by intro j l _ p; have := (s.onPair (i:=i)
        (by omega) (by omega) j).mp p; omega),
      pop0 (l:=r) (r:=r+i) (by intro j l h p; have := (s.onPair (i:=i)
        (by omega) (by omega) j).mp p; omega),Nat.add_zero,Nat.zero_add]
  apply popEq
  intro j l h
  rw [s.onPair (by omega) (by omega),and_iff_left (by omega)]

theorem Mouth.piers (σ : Pass a c) (s : Mouth a c r m t P)
    (h : sky a r t P%2=0 ∨ top a P r) : failed a c σ.J P (a+(r+t)) := by
  by_cases k : sky a r t P%2=0
  · exact s.small σ (i:=0) (by omega) (by rw [s.high (by omega),Nat.add_zero]; exact k)
  have p := h.resolve_left k
  have := s.big; have := s.near
  unfold sky at k
  rw [Gap.add _ (j:=r+1) (by omega) (by omega),popSingle (Nat.le_refl _) (by omega)
    p (by intro i l u _; omega)] at k
  exact s.small σ (i:=1) (by omega) (by rw [s.high (by omega)]; omega)
#print axioms Mouth.piers
end
end Layers
