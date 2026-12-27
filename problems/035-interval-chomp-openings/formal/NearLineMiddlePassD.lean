import NearLineMiddlePassWindow
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem reverseB (s : Size a c) (_x₀ : a≤x) (xl : x<2*a) (u : y≥2*a)
    (p : P x) (q : P y) (g : ¬D a c x y)
    (w : Loss a c off (duo a c P x y)) : pair a c P x y := by
  have := s.width; have := s.offset
  have eq : duo a c P x y=duo a c P y x := by
    funext z;apply propext;rw [duoEq,duoEq];exact and_congr_right (fun _=>and_comm)
  exact ⟨⟨⟨q,g⟩,w⟩,survives p (by omega) (by omega),by rw [eq] at w;exact w⟩

theorem Zone.dPair (s : Size a c) (f : Zone a c P) (mid : MiddleLaw a c) (pt : ProtectedTarget a c)
    (l : c≤j) (u : j≤a-3) (e : j%2=0)
    (d : j-(c-1)≤x) (v : x<j) (q : j<(c-2)+(c-1) → x<c-2) :
    pair a c P (a+j) (3*a+x) := by
  have := s.width;have := s.offset;have := s.even
  let R := cut a c P (a+j)
  let Q := duo a c P (a+j) (3*a+x)
  have t : R (3*a+x) := (f.interval s l u (by omega)).mpr (.inr ⟨by omega,by omega⟩)
  have a₀ : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  have b : inBand a j Q := f.hitB s (by omega) (by omega)
  have c₀ : ∀ i, i<c-2 → Q (2*a+i) := fun i r=>
    survives ((f.interval s l u (by omega)).mpr (.inl (by omega))) (by omega) (by omega)
  have g : ∀ z, Q z → z<2*a+j ∨ 3*a+(j-(c-1))≤z ∧ z<3*a+j := by
    intro z p
    by_cases i : z<2*a
    · exact .inl (by omega)
    exact (f.interval s l u (by omega)).mp p.1
  have h : NearPass.T a Q a%2=0 := by
    have v : NearPass.T a Q a=NearPass.T a R a := cPop (by omega) (by omega)
    rw [v];exact (f.T s l u) ▸ e
  refine reverseB s (by omega) (by omega) (by omega)
    (f.C _ (by omega) (by omega)) t.1 t.2 ?_
  by_cases k₀ : j<(c-2)+(c-1)
  · have x₀ := q k₀
    refine mid a₀ (by omega) (by unfold k;omega) b c₀ g h ?_ ?_
    · have m : pop R (3*a) (3*a+(c-2)) = (3*a+(c-2))-(3*a+(j-(c-1))) := by
        rw [Gap.add _ (j:=3*a+(j-(c-1))) (by omega) (by omega),
          pop0 (l:=3*a) (by intro z i d k;have := (f.interval s l u (by omega)).mp k;omega),
          popfull (l:=3*a+(j-(c-1))) (fun z i d=>(f.interval s l u (by omega)).mpr (.inr ⟨i,by omega⟩)),
          Nat.zero_add]
      have r : pop Q (3*a) (3*a+(c-2))+1 = pop R (3*a) (3*a+(c-2)) :=
        dPop (by omega) (by omega) (by omega) t
      change pop Q _ _%2=0
      omega
    rw [popfull (by
      intro z i d
      exact survives ((f.interval s l u (by omega)).mpr (.inr ⟨by omega,d⟩)) (by omega) (by omega))]
    omega
  refine (pt a₀ (j:=j) (by omega) u b c₀ g).mpr ⟨h,?_⟩
  have r : pop Q (3*a) (3*a+j)+1 = pop R (3*a) (3*a+j) :=
    dPop (by omega) (by omega) (by omega) t
  have m : pop R (3*a) (3*a+j)=c-1 := f.Dsize s l u
  change pop Q _ _%2=0
  omega

theorem Zone.dReply (s : Size a c) (f : Zone a c P) (mid : MiddleLaw a c) (pt : ProtectedTarget a c)
    (l : 0<x) (u : x<a-3) (e : x≠c-2) :
    ∃ j, pair a c P (a+j) (3*a+x) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  by_cases t : x<c-2
  · exact ⟨c,f.dPair s mid pt (by omega) (by omega) (by omega) (by omega) (by omega) (fun _=>t)⟩
  by_cases j : x<2*(c-1)
  · exact ⟨2*(c-1),f.dPair s mid pt (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)⟩
  exact ⟨x+2-x%2,f.dPair s mid pt (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)⟩
#print axioms Zone.dReply

end
end NearPass.Band
