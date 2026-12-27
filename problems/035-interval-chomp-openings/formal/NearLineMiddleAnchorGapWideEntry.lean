import NearLineMiddleAnchorGapWideCool
import NearLineMiddleSwitchOddSpec
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem toHot (s : Size a c) (f : Switch.Wide a c h y t P) : Hot a c h y t P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.lt;have := f.top
  have w : ∀ z, a+(c-3)≤z → z<2*a-1 → (P z ↔ z≠a+k a c+t) :=
    fun z d u=> (f.high z d (by omega)).trans (and_iff_left (by omega))
  have last : ¬P (2*a-1) := fun p=>((f.high _ (by omega) (by omega)).mp p).2 rfl
  have single : pop P (2*a-1) (2*a)=0 :=
    pop0 fun z l v p=>last (by rwa [show 2*a-1=z by omega])
  have two : ∀ l,a+(c-3)≤l → l≤a+k a c+t → pop P l (2*a)+2=2*a-l := by
    intro l n u
    have := Spine.missingCount (P:=P) u (r:=2*a-1) (by omega)
      (fun z d v=>w z (by omega) v)
    rw [Gap.add _ (j:=2*a-1) (by omega) (by omega)]
    omega
  have endB : pop P (a+(c-3)) (2*a)%2=0 := by have := two _ (Nat.le_refl _) (by omega);omega
  have n : pop P a (a+h+1)=h := by
    rw [pop,ite_eq_left (by omega),bit0 f.first,popfull (by
      intro z l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.prefixB _ (by omega))]
    omega
  have m : pop P (a+(y-2)) (a+y+1)=2 := by
    rw [pop,ite_eq_left (by omega),bit0 f.second,popfull (by
      intro z l u
      rcases show z=a+(y-2) ∨ z=a+(y-1) by omega with rfl|rfl
      · exact f.pre.1
      exact f.pre.2)]
    omega
  have full : ∀ i,i<h → P (2*a+i) := fun i u=>(f.near _ (by omega) (by omega)).mpr (by omega)
  refine ⟨f.toFrame,f.low,f.odd,f.span,f.even,f.lt,f.top,f.prefixB,f.first,f.mid,f.pre,f.second,f.endB,
    (w _ (by omega) (by omega)).mpr (by omega),(w _ (by omega) (by omega)).mpr (by omega),
    ?_,?_,last,full 0 (by omega),full 1 (by omega),?_,full _ (by omega),?_,f.far,f.count⟩
  · unfold H;have := two (a+k a c+2) (by omega) (by omega);omega
  · have := f.mid.even (by omega);have := f.endB.even (by omega)
    unfold above
    rw [Gap.add _ (j:=a+(h+1)) (by omega) (by omega),
        Gap.add _ (l:=a+(h+1)) (j:=a+(y-2)) (by omega) (by omega),
        Gap.add _ (l:=a+(y-2)) (j:=a+(y+1)) (by omega) (by omega),
        Gap.add _ (l:=a+(y+1)) (j:=a+(c-3)) (by omega) (by omega)]
    rw [Nat.add_assoc] at n m;omega
  · intro i d u _
    rw [f.near _ (by omega) (by omega),f.near _ (by omega) (by omega)];omega
  intro z d u p;have := (f.near _ (by omega) u).mp p;omega

theorem Hot.roof (s : Size a c) (f : Hot a c h y t P) (z : Nat) (p : P z) : z<3*a := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  by_cases g : 2*a+k a c≤z
  · have := f.far z g p;omega
  omega

theorem Hot.ec (s : Size a c) (f : Hot a c h y t P) : L a c P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  have n := (wholeRow f.c0 f.c1 f.cp).even (by omega)
  unfold L
  rw [Gap.add _ (j:=2*a+h) (by omega) (by omega),pop0 f.near,
    show 2*a+h=2*a+(h-1)+1 by omega,pop,ite_eq_left (by omega),bit1 f.tip]
  omega

theorem Hot.strict (s : Size a c) (f : Hot a c h y t P) (i : Nat) (u : Left a c P i)
    (j : Nat) (v : Right a c P j) : i<j := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  have := f.far _ (by omega) v.2
  by_cases d : i<h
  · omega
  exact False.elim (f.near _ (by omega) (by have := u.1;omega) u.2)
end
end NearPass.Anchor.Gap
