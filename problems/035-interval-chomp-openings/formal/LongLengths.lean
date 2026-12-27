import InitialLengths
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
open Blocks

theorem raised (s : Params a c r m) (u : t<m) :
    Deck a c r m (seg (2*a+t)) := by
  have := s.away; have := s.length; have := s.a0
  refine ⟨⟨⟨s,?_,?_⟩,?_⟩,?_⟩
  · intro _ d; unfold seg at d; omega
  · intro i g j h; unfold seg at *; unfold D at h; omega
  · intro i h; unfold seg; omega
  · rw [totalB,popfull (P:=T a (seg (2*a+t))) (by intro i _ h; unfold T seg; omega),Nat.sub_zero]; omega

theorem wholeB (a t : Nat) : intactTo a (seg (2*a+t)) a :=
  fun _ l => by unfold T seg; omega

theorem longEven (s : Params a c r m) (u : t<m-3) (g : t%2=0) :
    goodAt a c off (seg (2*a+t)) (t+1) := by
  have := s.away; have := s.length; have := s.size
  have h : Ready a c m allPts := whole ..
  have b := arc s h (i:=t+1) (by omega) (by omega)
  have e : cut a c (seg (2*a+t)) (t+1) =
      cut a c (cut a c allPts (t+1)) (2*a+t) := by
    funext y; apply propext
    simp only [cut,seg,allPts,true_and,D]; omega
  exact ⟨by unfold seg; omega,by rw [e]; exact b.endC _ (by omega)⟩

theorem longOdd (s : Params a c r m) (u : t≤m-3) (g : t%2=1) :
    Loss a c off (seg (2*a+t)) := by
  have := s.away; have := s.length; have := s.size; have := s.em
  let P := seg (2*a+t)
  have d : Deck a c r m P := raised s (by omega)
  have all : intactTo a P a := wholeB a t
  have l (i) (u : i≤a) : left a P i=i := by
    rw [left,popfull (P:=T a P) (fun _ _ h => all _ (by omega)),Nat.sub_zero]
  have h : right a r P t=m-t := by
    rw [right,popfull (P:=T a P) (fun i _ h => all i h)]; omega
  have v : Bright a c r m t P := by
    refine ⟨d,by omega,g,fun _ k => all _ (by omega),⟨by rw [l _ (by omega),g],by omega⟩,
      s.cross (fun _ h => all _ (by omega)),?_⟩
    rw [fee,centers,popfull (P:=T a P) (l:=t) (r:=m) (fun _ _ k => all _ (by omega)),
      popfull (P:=T a P) (l:=m) (r:=r) (fun _ _ k => all _ (by omega))]
    omega
  have w0 : top a P 0 := by unfold top P seg; omega
  refine v.turn (plain a c) (.inl ⟨w0,all 2 (by omega)⟩) (all 1 (by omega)) ?_ ?_
  · intro i k e
    apply d.opposition (plain a c) k v.z
    intro w
    have f := (pair.ext s k w).2
    have i0 := w.1; rw [l _ (by omega)] at i0
    rw [d.prefixC f,linePop (d:=min t i) (by omega)
      (by intro j _ k; unfold top P seg; omega)]
    omega
  intro i p
  have q : i<t := by unfold top P seg at p; omega
  have b := arc s (show Ready a c m allPts from whole ..) g (by omega)
  have e : cut a c P t=cut a c allPts t := by
    funext y; apply propext; simp only [cut,P,seg,allPts,true_and,D]; omega
  apply answer (y:=t) ⟨d.floor _ (by omega),by unfold D; omega⟩
  rw [swap,duo,e]
  exact b.endC i q
#print axioms longEven
#print axioms longOdd
end
end Layers
