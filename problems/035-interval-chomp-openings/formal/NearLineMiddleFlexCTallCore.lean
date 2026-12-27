import NearLineMiddleFlexCTallNear
import NearLineMiddleFlexCTallLate
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Tall
open Anchor.Reserve Switch
variable {u v q d : Nat}

def Spike (a c x : Nat) := 3*a-2≤x ∧ (x<3*a+(c-2) ∨ x=4*a-5)

theorem keep (s : Size a c) (f : Flex a c (a-4) P) (g : Spike a c x) :
    Flex a c (a-4) (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold Spike at g
  refine ⟨⟨f.toFrame.keep (by omega),f.lo,f.hi,f.odd,
    fun _ l t=>survives (f.fullB _ l t) (by omega) (by omega),
    fun _ l t=>⟨fun p=>(f.fullC _ l t).mp p.1,
      fun h=>survives ((f.fullC _ l t).mpr h) (by omega) (by omega)⟩,
    fun _ l t y=>survives (f.fullD _ l t y) (by omega) (by omega)⟩,
    f.wide,fun p=>f.pin p.1,fun _ p=>f.roof _ p.1⟩

theorem assemble (s : Size a c) (fl : FlankLaw a c) (f : Flex a c (a-4) P)
    (z : ¬P (3*a-3)) (n : ¬Bad a c P)
    (small : ∀ t,2≤t → t<c-2 → t%2=0 → Quiet a c P (a+t))
    (mid : ¬P (3*a-1) → Quiet a c P (a+(c-2)))
    (near : ∀ t,t<c-2 → Quiet a c P (2*a+t))
    (y : Quiet a c P (3*a-2)) (x : Quiet a c P (3*a-1))
    (top : Quiet a c P (4*a-5))
    (low : ∀ t,t<c-2 → P (3*a+t) → Quiet a c P (3*a+t)) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨b,w⟩
  by_cases j : b<2*a
  · exact f.noB s small mid (fun _ l h d=>fl f n (by omega) (by omega) d)
      (lastAny s f.toCore f.roof (by omega)) j w
  by_cases r : b<3*a
  · by_cases e : b=3*a-2
    · exact y (e ▸ w)
    by_cases e' : b=3*a-1
    · exact x (e' ▸ w)
    have : b≠3*a-3 := fun h=>z (h ▸ w.1)
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt j)
    by_cases h : d<c-2
    · exact near _ h w
    have := (f.fullC _ (by omega) (by omega)).mp w.1
    obtain ⟨_,g⟩:=f.cReply s (by omega : c-2≤d) (by omega) (by omega)
    exact refute g.2 w
  by_cases e : b=4*a-5
  · exact top (e ▸ w)
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt r)
  by_cases h : d<c-2
  · exact low _ h w.1 w
  have j : d≠c-2 := fun z=>f.pin (z ▸ w.1)
  have := f.noD s w.1 (by omega) (f.roof _ w.1)
  obtain ⟨_,m⟩:=f.dReply s (by omega : c-1≤d) (by omega) (by omega)
  exact refute m.2 w

theorem capZero (s : Size a c) (fl : FlankLaw a c)
    (f : Flex a c (a-4) P) (z : ¬P (3*a-3)) (y : ¬P (3*a-2)) (x : ¬P (3*a-1))
    (no : ¬P (4*a-5)) (n : ¬Bad a c P) (odd : weight a c P%2=1)
    (cap : ∃ u,u<c-2 ∧ P (3*a+u) ∧ Run P (3*a) (3*a+u) ∧ Tail a c P u)
    (d : (∃ r,c-4≤r ∧ Trace P (3*a) (3*a+r) 3 ∧ (r=c-4 → P (3*a+r))) ∨
       (P (3*a) ↔ P (3*a+1))) :
    Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have step : ∀ t,t<c-2 → P (3*a+t) → pair a c P (a+(c-2)) (3*a+t) := by
    intro t j h
    apply f.stepD s (by omega) (by omega) (by omega) (fun _=>x) (by omega) j h
    refine .inl ⟨j,?_,.inl rfl⟩
    unfold LowParity;rw [show c-2-(c-1)=0 by omega,Nat.add_zero];exact odd
  refine assemble s fl f z n ?_ ?_ (fun _ j=>ordinary s f z (iff_of_false y x) d j)
    (fun p=>y p.1) (fun p=>x p.1) (fun p=>no p.1) (fun t l h=>refute (step t l h).2)
  · intro t j h e
    by_cases b : t=c-4
    · exact late s f z x y b cap (by omega) h e
    clear cap d
    apply oddTail s f.toFrame f.fullB (f.before s (by omega) (by omega))
      (f.before s (by omega) (by omega)) j (by omega)
    rw [tally s (by omega) (fun _ j h=>f.before s j (by omega))]
    unfold Anchor.far
    rw [Gap.add _ (j:=2*a+k a c+t) (by omega) (by omega),
      pop0 (r:=2*a+k a c+t) (by intro v l r p;have :=p.2;unfold D at this;omega),
      Gap.add _ (l:=2*a+k a c+t) (j:=3*a-4) (by omega) (by omega),
      popfull (P:=cut a c P (a+t)) (l:=2*a+k a c+t) (r:=3*a-4) (fun v l r=>⟨(f.fullC _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩),
      pop0 (l:=3*a-4) (by
        intro v l r p
        have : v≠3*a-3 := fun e=>z (e ▸ p.1)
        have : v≠3*a-2 := fun e=>y (e ▸ p.1)
        have : v≠3*a-1 := fun e=>x (e ▸ p.1)
        exact (f.fullC _ (by omega) (by omega)).mp p.1 (by omega))]
    omega
  obtain ⟨t,j,h,_⟩:=cap
  exact fun _=>refute (step t j h).1

#print axioms capZero
end Tall
end
end NearPass.Index
