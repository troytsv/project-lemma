import NearLineMiddleHighATests
namespace NearPass.High
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

structure Solo (a c b : Nat) (P : Board) : Prop where
  field : closed a c P
  low : b<c-2
  n : ground a P%2=0
  total : U a P (k a c)%2=1
  span : ∀ y, P y → y<a ∨ (a+b≤y ∧ y<a+k a c) ∨ y=a+k a c+b
  top : P (a+k a c+b)
  exit : pop P (k a c+b+1) a%2=0 ∨ ∃ t, b<t ∧ t<d a c ∧ P t ∧ U a P t%2=0

theorem soloA (s : Size a c) (u : Solo a c b P) (p : P x) (l : x<a)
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

theorem soloHead (s : Size a c) (u : Solo a c b P) (l : k a c≤x)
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

theorem soloB (s : Size a c) (u : Solo a c b P) (p : P x)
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

theorem soloSparse (s : Size a c) (u : Solo a c b P) (p : P x)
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
end
end NearPass.High
