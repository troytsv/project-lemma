import NearLineMiddleAnchorGapSpec
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Node (a c l v : Nat) (P : Board) extends Frame a c P where
  pos : 0<l
  odd : l%2=1
  top : l<c-3
  mode : v=0 ∨ (v=2 ∧ l=1 ∧ P (2*a+2))
  row : ∀ i, i≤l ∨ i≤2 → P (a+i)
  low : U a P (c-2)%2=0
  eb : above a P%2=0
  high : ∀ z, a+k a c<z → z<2*a → (P z ↔ z≠a+k a c+v)
  front : ∀ i, i<l → P (2*a+i)
  hole : ¬P (2*a+l)
  even : T a P (c-2)%2=0
  edge : v=0 → l=1 → P (2*a+(c-3))
  extra : pairs P (2*a+(c-2)) (2*a+k a c)
  roof : ∀ z, P z → z<2*a+k a c

structure Changes (a c : Nat) (P Q : Board) : Prop where
  low : ∀ i, i<c-2 → (Q (a+i) ↔ P (a+i))
  center : ∀ n, c-2≤n → n≤k a c → n%2=0 → ¬P (a+n) → pairs P (a+(c-2)) (a+n) →
    ¬Q (a+n) ∧ pairs Q (a+(c-2)) (a+n)
  row : ∀ i, i<c-2 → (Q (2*a+i) ↔ P (2*a+i))

theorem Node.b0 (f : Node a c l v P) : P a := f.row 0 (.inr (by omega))
theorem Node.b1 (f : Node a c l v P) : P (a+1) := f.row 1 (.inr (by omega))
theorem Node.b2 (f : Node a c l v P) : P (a+2) := f.row 2 (.inr (by omega))
theorem Node.c0 (f : Node a c l v P) : P (2*a) := f.front 0 f.pos

theorem Node.pen (s : Size a c) (f : Node a c l v P) : P (2*a-2) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  exact (f.high _ (by omega) (by omega)).mpr (by omega)

theorem Node.last (s : Size a c) (f : Node a c l v P) : P (2*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  exact (f.high _ (by omega) (by omega)).mpr (by omega)

theorem Node.cnt (s : Size a c) (f : Node a c l v P) :
    H a c P 2+(if v=2 then 1 else 0)=c-3 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  unfold H;split
  · have n : pop P (a+k a c+2) (2*a)+1=2*a-(a+k a c+2) :=
      Spine.missingCount (i:=a+k a c+v) (by omega) (by omega) (fun z b u => f.high _ (by omega) u)
    omega
  rw [popfull (fun z b u => (f.high _ (by omega) u).mpr (by omega))];omega

theorem Node.total (s : Size a c) (f : Node a c l v P) : T a P a%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  have n := f.even;have d := f.extra.even (by omega);unfold T at n ⊢
  rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
    Gap.add _ (l:=2*a+(c-2)) (j:=2*a+k a c) (by omega) (by omega),
    pop0 (l:=2*a+k a c) (fun z b u p => by have := f.roof _ p;omega)]
  omega

theorem Node.c3 (s : Size a c) (f : Node a c l v P) (p : P z) (b : 2*a+3≤z) :
    P (a+3) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤z)
  have := f.roof _ p
  exact Hall.forced s f.toFrame p (by omega) (by omega) (by omega) (by omega)

theorem Node.atTwo (_s : Size a c) (f : Node a c l v P) (d : l=1) (u : P (2*a+2))
    (g : ∀ z, P z → z<2*a+3) : Twin a c 2 P := by
  refine ⟨f.toFrame,f.b0,f.b1,f.c0,u,?_⟩
  intro z p b
  have := g _ p
  have n : z≠2*a+l := fun e=>f.hole (e ▸ p)
  omega
end
end NearPass.Anchor.Gap
