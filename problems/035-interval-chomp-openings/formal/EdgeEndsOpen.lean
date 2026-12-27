import EdgeEndsHigh
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

variable {v : Nat}
theorem startGood (s : Size a c) (w : Strips a c) (b : Support a c) (d : StartB a c v P) :
    Good a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have := d.side
  refine strategy (StartB a c v) ?_ ⟨2*a+v,fun y q => by have g := d.bound _ q; omega⟩ d
  intro Q u
  have al := u.al s; obtain ⟨n,o⟩ := fullNO s al
  have n0 : N c Q%2=0 := by omega
  refine ⟨safeN s u.toFloor n0,?_⟩
  intro x p
  by_cases safe : mark a c (cut a c Q x)
  · exact .inl safe
  have l := restrictX s u.toFloor n0 p safe
  have i := u.bound x p
  by_cases early : x<a+v
  · have k := ((u.exactB x early).mp p).1; unfold initial hole at k
    by_cases r : x<c+1
    · exact solved (al (c+2) (by omega)) (by unfold D; omega)
        (u.across s w l (by omega) ⟨by omega,by omega⟩ p (al _ (by omega))
          (mustZ s u.toFloor n0 l (by omega) p safe))
    by_cases j : x<a+4-2*c
    · exact u.late s w p (by omega) j
    by_cases m : x<a
    · rcases u.mask s with ⟨_,_,t,_⟩|⟨_,h,_⟩
      · exact False.elim (safe (.inl (pinQ s u.toFloor (by omega) m (.inl t))))
      exact False.elim (safe (.inl (qLock s u.toFloor (by omega) m (.inr h))))
    by_cases j : x≤a+2 ∨ v=a+2 ∧ x=a+3
    · exact solved (al (c+1) (by omega)) (by unfold D; omega) (u.early s w (by omega) j p)
    have q := u.present s (x:=a+c+1) (by omega) (by omega) (by omega)
    by_cases reg : x<a+c+1
    · exact solved q (by unfold D; omega) (u.reg s w b (by omega) reg p (by omega))
    by_cases bp : x=a+c+1
    · subst x
      have q' := u.present s (x:=a+c+2) (by omega) (by omega) (by omega)
      exact solved q' (by unfold D; omega) (u.ePair s w (by omega) (by omega) q')
    apply solved q (by unfold D; omega)
    rw [swapped]; exact u.ePair s w (by omega) early p
  obtain ⟨y,j,k,q,e⟩ := popOther (show 2*a+v+1-c≤x by omega) (by omega) p u.even
  have g : ¬D a c x y := by unfold D; omega
  have ev := cnt (l:=2*a+v+1-c) (r:=2*a+v) (by omega) (by omega) p q g
  rw [ite_eq_left (by omega),ite_eq_left (by omega)] at ev
  have f := u.even
  refine reply q g ⟨floorD s u.toFloor (by omega) (by omega) (by omega) (by omega),
    (u.shut.after s _).after s _,u.side,?_,fun z p => u.bound _ p.1.1,by omega⟩
  intro z h; rw [duo_eq,u.exactB z h]; unfold Gone D initial hole; omega

theorem outside (s : Size a c) (h : v=a ∨ v=a+2) :
    StartB a c v (duo a c (initial a c) v (2*a+v-1)) := by
  have := s.width; have := s.offset; have := s.even
  refine ⟨floorD s (firstFloor s) (by omega) (by omega) (by omega) (by omega),
    ((full s).after s _).after s _,h,?_,?_,?_⟩
  · intro y i; rw [duo_eq]; unfold Gone D initial hole; omega
  · intro y q; unfold duo cut D at q; omega
  have e : pop (duo a c (initial a c) v (2*a+v-1)) (2*a+v+1-c) (2*a+v)+1 =
      pop (initial a c) (2*a+v+1-c) (2*a+v) :=
    popDrop (by omega) (by omega) (.inr (show a-3≤2*a+v-1 by omega))
      (by intro y i j; rw [duo_eq]; unfold Gone D initial hole; omega)
  rw [popfull (P:=initial a c) (by intro y i j; exact .inr (by omega))] at e; omega

theorem center (s : Size a c) (w : Strips a c) :
    Good a c (duo a c (initial a c) (a+1) (a+c+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  let Q := duo a c (initial a c) (a+1) (a+c+1)
  have eq : ∀ y, Q y ↔ (initial a c y ∧ y≠a+1 ∧ y≠a+c+1 ∧ y<2*a+1) := by
    intro y; unfold Q; rw [duo_eq]; unfold Gone D initial hole; omega
  have al : AllLow a c Q := fun y h => (eq y).mpr ⟨.inl h,by omega⟩
  have b : Below a c (2*a+1) Q := by
    intro y q; have g := (eq y).mp q; unfold initial hole at g; unfold plain; omega
  have z : Z a c Q=a+c+1-(a+2) := popfull (by
    intro y i j; exact (eq y).mpr ⟨.inr (by omega),by omega⟩)
  have e : pop Q (a+c+2) (2*a+1)=2*a+1-(a+c+2) := popfull (by
    intro y i j; exact (eq y).mpr ⟨.inr (by omega),by omega⟩)
  have t : toe a Q=1 := bit1 ((eq _).mpr ⟨.inr (by omega),by omega⟩)
  have h : edge a Q=1 := by
    unfold edge
    rw [bit1 ((eq a).mpr ⟨.inr (by omega),by omega⟩),
      bit0 (show ¬Q (a+1) from fun p => ((eq _).mp p).2.1 rfl)]
  exact secondGood s w (P:=Q) ⟨⟨rack s (((full s).after s _).after s _)
    (floorD s (firstFloor s) (by omega) (by omega) (by omega) (by omega)) al b,by omega⟩,
    al,h,by omega,by omega,by omega⟩

theorem negative (s : Size a c) (w : Strips a c) (b : Support a c)
    {x : Nat} (l : a≤x) (r : x≤a+2) : ¬goodAt a c (mark a c) (initial a c) x := by
  have := s.width; have := s.offset
  intro q
  apply (recursion.mp q.2).2
  by_cases e : x=a+1
  · subst x
    exact ⟨a+c+1,⟨.inr (by omega),by unfold D; omega⟩,center s w⟩
  exact ⟨2*a+x-1,⟨.inr (by omega),by unfold D; omega⟩,startGood s w b (outside s (by omega))⟩

#print axioms negative
end
end EdgeEnds
