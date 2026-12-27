import NearLineMiddlePassCoreB
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Core.cPair (s : Size a c) (f : Core a c i P)
    (l : (c-2)+(c-1)≤z) (r : z≤a-3) (j : c-2≤t) (h : t<z) (u : t≠i)
    (q : (z≤i ∧ z%2=1) ∨ (i<z ∧ z%2=0))
    (d : t≤z-(c-1) ∨ ((c-2)+(c-1)<z ∧ (min i t-(z-(c-1)))%2=0)) :
    pair a c P (a+z) (2*a+t) := by
  have := s.width;have := s.offset
  let Q := finish a c P z (2*a+t)
  have p := (f.trialC s l r (by omega : 2*a≤2*a+t) (by omega)).mpr ⟨by omega,by omega⟩
  have frame : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  apply reverseB s (by omega) (by omega) (by omega) (f.fullB _ (by omega) (by omega)) p.1 p.2
  apply (f.block s l r frame (fun _ h=>h.1) (fun _ j h=>survives h (by omega) (by omega))).mpr
  constructor
  · have cnt : T a Q a+1=T a (trial a c P z) a := dPop (by omega) (by omega) (by omega) p
    have c' := f.countC s l r
    split at c' <;> omega
  have bound : ∀ x, 3*a≤x → Q x → 3*a+(z-(c-1))≤x ∧ x<3*a+min i t := by
    intro x k g
    have := f.span s l r g.1;have := g.2;unfold D at this;omega
  by_cases n : min i t≤z-(c-1)
  · rw [pop0 (by intro x k w p;have := bound _ k p;omega)]
  obtain ⟨m,e⟩ := d.resolve_left (by omega)
  have y : ∀ x, 3*a+(z-(c-1))≤x → x<3*a+min i t → Q x := by
    intro x k u
    exact survives ((f.trialD s m r (by omega) (by omega)).mpr (by omega)) (by omega) (by omega)
  rw [Gap.add _ (j:=3*a+(z-(c-1))) (by omega) (by omega),
    Gap.add _ (l:=3*a+(z-(c-1))) (j:=3*a+min i t) (by omega) (by omega),
    pop0 (l:=3*a) (by intro x k w p;have := bound _ k p;omega),
    pop0 (l:=3*a+min i t) (by intro x k w p;have := bound _ (by omega) p;omega),
    popfull y]
  omega

theorem Core.cReply (s : Size a c) (f : Core a c i P)
    (j : c-2≤t) (w : t<a-3) (u : t≠i) :
    ∃ z, pair a c P (a+z) (2*a+t) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have := f.long s;have := f.hi; have := f.odd;have := f.lo
  unfold k at this
  by_cases n : t≤a+1-c-4
  · by_cases e : (t+(c-1)≤i ∧ (t+(c-1))%2=1) ∨ (i<t+(c-1) ∧ (t+(c-1))%2=0)
    · exact ⟨_,f.cPair (z:=t+(c-1)) s (by omega) (by omega) j (by omega) u e (.inl (by omega))⟩
    exact ⟨_,f.cPair (z:=t+(c-1)+1) s (by omega) (by omega) j (by omega) u (by omega) (.inl (by omega))⟩
  by_cases b : t<i ∧ t%2=0
  · exact ⟨_,f.cPair (z:=i) s (by omega) (by omega) j (by omega) u (by omega)
      (.inr ⟨by omega,by omega⟩)⟩
  exact ⟨_,f.cPair (z:=a-3) s (by omega) (by omega) j (by omega) u (by omega)
    (.inr ⟨by omega,by omega⟩)⟩

#print axioms Core.cReply

end
end NearPass.Fold
