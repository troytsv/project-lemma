import EightHeadWindow

namespace EightHeadCore
open Interval
open Rim hiding ground
open MiddlePass
noncomputable section
variable {a c x y i j b v r t z : Nat} {P : Board}
set_option maxHeartbeats 1000000
open MiddlePass.High

-- MiddleHighASolo with the lower offset bound relaxed to eight.
theorem soloA (s : Range a c) (u : Solo a c b P) (p : P x) (l : x<a)
    (lo : x≤b ∨ b<x ∧ x<d a c) : ¬Loss a c off (cut a c P x) := by
  have := s.offset; have := s.width; have := u.low
  have g := ground_one l p c; have n := u.n
  have v := u.field.cutAt (Nat.zero_le x)
  rcases lo with lo|⟨i,j⟩
  · have w : centered a c (b+1) (cut a c P x) := by
      intro z h; have := u.span z h.1; have := h.2
      unfold D k at *; omega
    intro h; have := ((center (by omega) (.inl (by omega)) v w).mp h).1; omega
  have w : nested a c (cut a c P x) := by
    intro z h; have := u.span z h.1; have := h.2
    unfold d at j; unfold D k at *; omega
  intro h; have := ((nest s v w).mp h).1; omega

theorem soloHead (s : Range a c) (u : Solo a c b P) (l : k a c≤x)
    (h : x≤k a c+b ∨ x=a+k a c+b) : ¬Loss a c off (cut a c P x) := by
  have := s.offset; have := s.width; have := u.low
  have w : nested a c (cut a c P x) := by
    intro z q; have := u.span z q.1; have := q.2
    unfold D k at *; omega
  have v : above a (cut a c P x)=U a P (k a c) := by
    unfold above
    rw [Gap.add _ (j:=a+k a c) (by omega) (by unfold k; omega),
      pop0 (l:=a+k a c) (by intro z i j q; have := w z q; unfold k at i; omega),Nat.add_zero]
    apply popEq; intro z i j
    exact ⟨fun t => t.1,fun t => ⟨t,by unfold D k at *; omega⟩⟩
  intro t
  have := ((nest s (u.field.cutAt (Nat.zero_le _)) w).mp t).2
  have := u.total; omega

theorem soloB (s : Range a c) (u : Solo a c b P) (p : P x)
    (l : a≤x) (h : x<a+k a c) : ¬Loss a c off (cut a c P x) := by
  have := s.offset; have := s.width; have := u.low
  let y := a+k a c+b
  have q : cut a c P x y := survives u.top (by unfold y; omega) (by unfold y k; omega)
  have w : nested a c (duo a c P x y) := by
    intro z r; have := u.span z r.1.1; have := r.2
    unfold y D k at *; omega
  have v : above a (duo a c P x y)=U a (cut a c P x) (k a c) := by
    unfold above
    rw [Gap.add _ (j:=a+k a c) (by omega) (by unfold k; omega),
      pop0 (l:=a+k a c) (by intro z i j r; have := w z r; unfold k at i; omega),Nat.add_zero]
    apply popEq; intro z i j
    exact ⟨fun t => t.1,fun t => ⟨t,by unfold y D; omega⟩⟩
  have g : U a (cut a c P x) (k a c)+1=U a P (k a c) := dPop (by unfold k; omega) l h p
  have n := u.total
  intro r
  unfold duo at v
  refine (recursion.mp r).2 ⟨_,q,(nest s ((u.field.cutAt (Nat.zero_le _)).cutAt
    (Nat.zero_le _)) w).mpr ⟨?_,by omega⟩⟩
  rw [ground_zero (by unfold y; omega),ground_zero l]; exact u.n

theorem soloSparse (s : Range a c) (u : Solo a c b P) (p : P x)
    (l : k a c+b<x) (h : x<a) (z : b<t) (j : t<d a c) (q : P t)
    (e : U a P t%2=0) : ¬Loss a c off (cut a c P x) := by
  have := s.offset; have := s.width; have := u.low
  have g : cut a c P x t := survives q (by unfold k d at *; omega) (by unfold d at j; omega)
  have w : nested a c (duo a c P x t) := by
    intro y r; have := u.span y r.1.1; have := r.2
    unfold d at j; unfold D k at *; omega
  have v : above a (duo a c P x t)=U a P t := by
    unfold above
    rw [Gap.add _ (j:=a+t) (by omega) (by unfold d at j; omega),
      pop0 (l:=a+t) (by intro y i g r; have := w y r; have := r.2; unfold D at *; omega),Nat.add_zero]
    apply popEq; intro y i m
    exact ⟨fun r => r.1.1,fun r => ⟨⟨r,by unfold D k d at *; omega⟩,by unfold D d at *; omega⟩⟩
  intro r
  have n := u.n; have := ground_one h p c
  have := ground_one (by unfold d at j; omega : t<a) g c
  unfold duo at v
  refine (recursion.mp r).2 ⟨_,g,(nest s ((u.field.cutAt (Nat.zero_le _)).cutAt
    (Nat.zero_le _)) w).mpr ⟨?_,by omega⟩⟩
  omega


-- MiddleHighAReturn with the lower offset bound relaxed to eight.
theorem pairGround (s : Range a c) (u : Solo a c b P) (p : P x) (l : k a c+b<x) (h : x<a)
    (e : pop P (k a c+b+1) a%2=0) :
    ∃ y, cut a c P x y ∧ Solo a c b (duo a c P x y) := by
  obtain ⟨y,i,j,g,ne⟩ := popOther (by omega) h p e
  have q := survives (a:=a) (c:=c) (x:=x) g ne (by omega)
  have d := u.field.cutAt (Nat.zero_le x)
  have n := u.n; have := ground_one h p c; have := ground_one j q c
  have := s.width; have := s.offset
  refine ⟨_,q,⟨d.cutAt (Nat.zero_le _),u.low,by unfold duo; omega,?_,fun z r => u.span z r.1.1,?_,.inl ?_⟩⟩
  · unfold U duo; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.total
  · exact ⟨⟨u.top,by unfold D; omega⟩,by unfold D; omega⟩
  have := dPop (a:=a) (c:=c) (l:=k a c+b+1) (by omega) (by omega) h p
  have := dPop (a:=a) (c:=c) (by omega) i j q
  unfold duo; omega

theorem single (s : Range a c) (u : Solo a c b P) : Loss a c off P := by
  have := s.offset; have := s.width
  induction e : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    apply recursion.mpr
    refine ⟨fun t => t,?_⟩
    rintro ⟨x,p,w⟩
    rcases u.span x p with h|⟨l,h⟩|h
    · by_cases v : x≤b ∨ b<x ∧ x<d a c
      · exact soloA s u p h v w
      have t : k a c≤x := by
        have m := u.field.1 x p; unfold first hole at m; unfold d at v; unfold k; omega
      by_cases j : x≤k a c+b
      · exact soloHead s u t (.inl j) w
      rcases u.exit with q|⟨t,l,r,g,d⟩
      · obtain ⟨y,g,d⟩ := pairGround s u p (by omega) h q
        have := u.low; have := u.span y g.1
        have f : y<2*a := by unfold k at *; omega
        have lt := Nat.lt_trans (dropSize a c g _ f) (dropSize a c p (2*a) (by omega))
        exact (recursion.mp w).2 ⟨_,g,ih _ (e ▸ lt) d rfl⟩
      exact soloSparse s u p (by omega) h l r g d w
    · exact soloB s u p (by omega) h w
    exact soloHead s u (by omega) (.inr h) w

theorem coveredOdd (s : Range a c) (u : Win a c r P) (f : FanLaw a c) :
    U a P (k a c)%2=1 := by
  have := s.offset; have := s.width; have := u.lt
  have v := far s u f
  have t : 0<r := by
    obtain ⟨x,i,j,_⟩ := popPoint (show pop P (a+k a c) (a+k a c+r)≠0 by omega)
    omega
  have p := survives (a:=a) (c:=c) (x:=k a c+r)
    (u.base (k a c) (by unfold k; omega) (.inr (by unfold k; omega))) (by omega) (by unfold k; omega)
  have d := (u.field.cutAt (Nat.zero_le (k a c+r))).cutAt (Nat.zero_le (k a c))
  have w : nested a c (duo a c P (k a c+r) (k a c)) := by
    intro z g; have := noC s u g.1; have := g.2
    unfold D k at *; omega
  have g : above a (duo a c P (k a c+r) (k a c))=U a P (k a c) := by
    unfold above
    rw [Gap.add _ (j:=a+k a c) (by omega) (by unfold k; omega),
      pop0 (l:=a+k a c) (by intro z i j q; have := w z q; unfold k at i; omega),Nat.add_zero]
    apply popEq; intro z i j
    exact ⟨fun t => t.1.1,fun t => ⟨⟨t,by unfold D k at *; omega⟩,by unfold D k at *; omega⟩⟩
  by_cases e : U a P (k a c)%2=0
  · exact False.elim (u.stop ⟨p,(nest s d w).mpr ⟨evenGround s u (by unfold k;omega) p,by unfold duo at g; rwa [g]⟩⟩)
  omega

end
end EightHeadCore
