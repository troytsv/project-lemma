import NearLineMiddleAnchorGapMain
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Gate (a c : Nat) (P : Board) : Prop where
  origin : P (2*a)
  one : ¬P (2*a+1)
  two : P (2*a+2)
  even : T a P (c-2)%2=0
  edge : P (2*a+(c-3))
  run : Ribbon P (2*a+3) (2*a+(c-2)) ∨
    ∃ x,4≤x ∧ x<c-3 ∧ x%2=0 ∧ ∀ i, i<c-2 → (P (2*a+i) ↔ i≠1 ∧ i≠x)

theorem Gate.copy (s : Size a c) (g : Gate a c P) (r : ∀ i,i<c-2 → (Q (2*a+i) ↔ P (2*a+i))) :
    Gate a c Q := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have eq : ∀ z,2*a≤z → z<2*a+(c-2) → (Q z ↔ P z) := by
    intro z l v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact r _ (by omega)
  refine ⟨(r 0 (by omega)).mpr g.origin,fun p=>g.one ((r 1 (by omega)).mp p),
    (r 2 (by omega)).mpr g.two,?_,(r _ (by omega)).mpr g.edge,?_⟩
  · unfold T;rw [popEq eq];exact g.even
  rcases g.run with z|⟨x,l,v,t,h⟩
  · exact .inl (z.byEq (fun _ l u=>eq _ (by omega) u))
  exact .inr ⟨x,l,v,t,fun i j=>(r i j).trans (h i j)⟩

theorem Gate.bounds (s : Size a c) (g : Gate a c P)
    (l : 0<y) (v : y<c-2) (e : T a P y%2=0) : 3≤y ∧ y≤c-4 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases h : y<3
  · have n : T a P y=1 := popSingle (by omega) (by omega) g.origin
      (fun z l u p=>by have : z≠2*a+1 := fun t=>g.one (t ▸ p);omega)
    omega
  by_cases t : y=c-3
  · have n := g.even;unfold T at n e
    rw [show 2*a+(c-2)=2*a+y+1 by omega,pop,ite_eq_left (show 2*a≤2*a+y by omega),
      bit1 (show P (2*a+y) from t ▸ g.edge)] at n
    omega
  omega

theorem Gate.three (g : Gate a c P) : T a P 3=2 := by
  unfold T; rw [show 2*a+3=2*a+2+1 by omega,pop,ite_eq_left (show 2*a≤2*a+2 by omega),bit1 g.two,
    popSingle (by omega) (by omega) g.origin (fun z l u p=>by
      have : z≠2*a+1 := fun t=>g.one (t ▸ p);omega)]

theorem Gate.cut (s : Size a c) (g : Gate a c P)
    (f : Frame a c P) (low : ∀ i,i<c-2 → P (a+i)) (eb : above a P%2=0)
    (high : ∀ z,a+k a c<z → z<2*a → P z) (roof : ∀ z,P z → z<2*a+k a c)
    (l : 0<y) (v : y<c-2) (e : T a P y%2=0) :
    Branch a c y (duo a c P (a+y) (2*a-2)) ∧
    H a c (duo a c P (a+y) (2*a-2)) 2%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨b,t⟩:=g.bounds s l v e
  let Q := duo a c P (a+y) (2*a-2)
  have eq : ∀ z,2*a≤z → (Q z ↔ P z ∧ z<2*a+y) := by
    intro z b;unfold Q;rw [duoEq];apply and_congr_right;intro p;have := roof _ p;unfold D;omega
  have n : above a Q+2=above a P := duoCount (low _ v) (high _ (by omega) (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have high' : ∀ z,a+k a c<z → z<2*a → z≠2*a-2 → Q z := fun z l u d=>
    (duoSame (by omega) (by omega) (by omega) d).mpr (high z l u)
  have u : H a c Q 2+1=2*a-(a+k a c+2) :=
    Spine.missingCount (i:=2*a-2) (by omega) (by omega)
      (fun z b t=>⟨fun p w=>p.2 (.inl w.symm),high' z (by omega) t⟩)
  change Branch a c y Q ∧ H a c Q 2%2=0
  refine ⟨⟨duoFrame f (by omega) (by omega),b,t,?_,by omega,(eq _ (by omega)).mpr ⟨g.origin,by omega⟩,
    fun p=>g.one p.1.1,(eq _ (by omega)).mpr ⟨g.two,by omega⟩,?_,?_,
    high' _ (by omega) (by omega) (by omega),fun p=>p.2 (.inl rfl),
    high' _ (by omega) (by omega) (by omega),high' _ (by omega) (by omega) (by omega),
    fun _=>by omega,fun _=>by omega,fun _=>by omega⟩,by omega⟩
  · intro i b;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (low _ b)];omega
  · unfold T;rw [Gap.add _ (j:=2*a+y) (by omega) (by omega),
      pop0 (l:=2*a+y) (fun z l _ q=>by have := ((eq z (by omega)).mp q).2;omega),
      popEq (Q:=P) (fun z l v=>(eq z l).trans (and_iff_left v)),Nat.add_zero]
    exact e
  intro z p;by_cases d : z<2*a
  · omega
  exact ((eq _ (by omega)).mp p).2

end
end NearPass.Anchor.Gap
