import MiddlePassLow
import MiddleHighA

namespace EightHeadCore
open Interval
open Rim hiding ground
open MiddlePass
noncomputable section
variable {a c x y i j b v r t z : Nat} {P : Board}
set_option maxHeartbeats 1000000

structure Range (a c : Nat) : Prop where
  offset : 8 ≤ c
  width : 3*c+1 ≤ a
  even : c%2=0
  odd : a%2=1


-- MiddlePassNest with the lower offset bound relaxed to eight.
theorem nest (s : Range a c) (g : closed a c P) (h : nested a c P) :
    Loss a c off P ↔ ground a P%2=0 ∧ above a P%2=0 := by
  have := s.width; have := s.offset
  apply center (b:=0) (by omega) (.inl (by omega)) g
  intro z p
  have := h _ p
  unfold D; omega


-- MiddlePassA with the lower offset bound relaxed to eight.
theorem countA (s : Range a c) (g : closed a c P) (f : allA a c P) :
    ground a P=a+1-c := by
  have := s.width; have := s.offset
  unfold ground
  rw [Gap.add _ (j:=a+2-2*c) (by omega) (by omega),
    Gap.add _ (l:=a+2-2*c) (j:=a+1-c) (by omega) (by omega),
    popfull (P:=P) (l:=0) (r:=a+2-2*c) (fun z _ u=>f _ (by omega) (.inl u)),
    pop0 (P:=P) (l:=a+2-2*c) (r:=a+1-c) (by
      intro z l u p;have := g.1 _ p; unfold first hole at this;omega),
    popfull (P:=P) (l:=a+1-c) (r:=a) (fun z l u=>f _ u (.inr l))]
  omega

theorem twoA (s : Range a c) (g : closed a c P) (f : allA a c P)
    (p : P x) (u : x<a) (q : P y) (v : y<a) (ne : x≠y)
    (w : b<a) (b0 : first a c b)
    (t : ∀ z, a≤z → ¬D a c x z → ¬D a c y z → z<2*a ∧ D a c b z)
    (e : above a (duo a c P x y)%2=0) : goodAt a c off (cut a c P x) y := by
  have j : cut a c P x y := survives q ne.symm (by omega)
  refine ⟨j,(center w b0 ((g.cutAt (Nat.zero_le x)).cutAt (Nat.zero_le y)) ?_).mpr ⟨?_,e⟩⟩
  · intro z k
    by_cases l : z<a
    · exact .inl l
    exact .inr (t z (by omega) k.1.2 k.2)
  · have := s.even;have := s.odd;have := s.width
    have := countA s g f
    have := ground_one u p c
    have := ground_one v j c
    omega


-- MiddlePassSpec with the lower offset bound relaxed to eight.
theorem middleA (s : Range a c) (h : Frame a c P) (l : c-1≤x) (u : x<d a c) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset
  unfold d at u
  rintro ⟨p,v⟩
  have k := twoA (x:=x) (y:=0) s h.field h.base p (by omega) (h.base 0 (by omega)
    (.inl (by omega))) (by omega) (by omega) (b:=0) (by omega) (.inl (by omega))
    (by unfold D; intro z t j r;omega) (by
      unfold above; rw [pop0 (by intro z i j t;have := t.2;have := t.1.2;unfold D at *;omega)])
  exact (recursion.mp v).2 ⟨_,k⟩


-- MiddlePassStar with the lower offset bound relaxed to eight.
theorem lowOnly (s : Range a c) (b : Star a c i P) (j : D a c x (tip a c i)) :
    nested a c (cut a c P x) ∧ above a (cut a c P x) = near a i (cut a c P x) := by
  have := s.width; have := s.offset; have := b.lt
  have f : ∀ z, cut a c P x z → z<a+i := fun z t =>
    (b.within z t.1).resolve_right (fun e=>t.2 (e.symm ▸ j))
  refine ⟨fun z t=>by have := f z t;omega,?_⟩
  unfold above near
  rw [Gap.add _ (j:=a+i) (by omega) (by omega),
    pop0 (l:=a+i) (by intro z l _ t;have := f z t;omega),Nat.add_zero]

theorem spare (s : Range a c) (b : Star a c i P)
    (h : ground a P%2=1) (v : P 0) :
    ∃ x, 0<x ∧ x<a ∧ P x ∧ ¬D a c x (tip a c i) := by
  have := s.width; have := s.offset; have := s.odd; have := b.lt
  apply Classical.byContradiction
  intro no
  have pred : ∀ x, 0<x → x<a → P x → D a c x (tip a c i) := by
    intro x l u p
    exact Classical.byContradiction fun t=>no ⟨x,l,u,p,t⟩
  have on : ∀ x, first a c x → D a c x (tip a c i) → P x :=
    b.field.2.2 _ b.far
  unfold tip k D at pred on
  unfold first hole at on
  have p₀ : pop P 0 (i+1)=1 := by
    apply popSingle (by omega) (by omega) v
    intro z l u p
    by_cases e : z=0
    · exact e
    have := pred z (by omega) (by omega) p;omega
  have p₁ : pop P (i+1) (a+2-2*c)=a+2-2*c-(i+1) :=
    popfull (fun z l u=>on z (by omega) (by omega))
  have p₂ : pop P (a+2-2*c) (a+1-c)=0 := by
    apply pop0; intro z l u p
    have := b.field.1 z p
    unfold first hole at this; omega
  have p₃ : pop P (a+1-c) (a+1-c+i+1)=a+1-c+i+1-(a+1-c) :=
    popfull (fun z l u=>on z (by omega) (by omega))
  have p₄ : pop P (a+1-c+i+1) a=0 := pop0 (by
    intro z l u p
    have := pred z (by omega) u p; omega)
  unfold ground at h
  rw [Gap.add _ (j:=i+1) (by omega) (by omega),
    Gap.add _ (l:=i+1) (j:=a+2-2*c) (by omega) (by omega),
    Gap.add _ (l:=a+2-2*c) (j:=a+1-c) (by omega) (by omega),
    Gap.add _ (l:=a+1-c) (j:=a+1-c+i+1) (by omega) (by omega)] at h
  omega

theorem truncate (s : Range a c) (b : Star a c i P)
    (h : ground a P%2=1) (u : near a i P%2=1) (v : P a) :
    ∃ x, P x ∧ Star a c i (cut a c P x) ∧ ground a (cut a c P x)%2=0 ∧
      near a i (cut a c P x)%2=1 ∧ cut a c P x a := by
  have := s.width; have := s.offset; have := b.lt
  have q : P 0 := b.field.2.2 _ v _ (.inl (by omega)) (by unfold D;omega)
  by_cases e : P 1 ∧ 1<i
  · have p : P 1 := e.1
    have := e.2
    have r : cut a c P 1 a := survives v (by omega) (by omega)
    refine ⟨1,p,b.keep (by unfold D tip k;omega),by have := ground_one (by omega : 1<a) p c;omega,?_,r⟩
    have t : near a i (cut a c P 1)=1 := by
      apply popSingle (by omega) (by omega) r
      intro z l j g
      have := g.2;unfold D at this;omega
    rw [t]
  obtain ⟨x,l,r,p,t⟩ := spare s b h q
  have w : cut a c P x a := survives v (by omega) (by omega)
  refine ⟨x,p,b.keep t,by have := ground_one r p c;omega,?_,w⟩
  have m : near a i (cut a c P x)=1 := by
    have : 0<i := by
      obtain ⟨j,f,g,_⟩ := popPoint (show pop P a (a+i)≠0 by unfold near at u;omega)
      omega
    apply popSingle (by omega) (by omega) w
    intro z d j g
    by_cases t : z=a
    · exact t
    exact False.elim (e ⟨b.field.2.2 _ g.1 _ (.inl (by omega)) (by unfold D;omega),by omega⟩)
  rw [m]

end
end EightHeadCore
