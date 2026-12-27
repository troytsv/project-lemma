import NearLineMiddlePassDryZero
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Chip (a c i n t : Nat) (tip : Bool) (P : Board) : Prop extends Core a c i P where
  pos : 0<t
  edge : t<c-2
  stamp : Stamp a c P n
  gap : ∀ z, 3*a<z → z<3*a+(c-2) → (P z ↔ z≠3*a+t)
  top : i=a-4 → (P (4*a-5) ↔ tip)
  limit : ∀ z, P z → z<4*a

def ChipLaw (a c i n t : Nat) (tip : Bool) := ∀ {P}, Chip a c i n t tip P → Loss a c off P
def Inner (c t : Nat) := t%2=1 ∧ t<c-3

structure Chips (a c : Nat) : Prop where
  x : ∀ i t, ChipLaw a c i 4 t false
  full : ∀ i t, k a c+3≤i → Inner c t → ChipLaw a c i 7 t false
  minus : ∀ i t, k a c+3≤i → ¬Inner c t → ChipLaw a c i 14 t false
  zt : ∀ t, Inner c t → ChipLaw a c (a-4) 5 t true
  yt : ∀ t, ChipLaw a c (a-4) 6 t true
  xt : ∀ t, ¬Inner c t → ChipLaw a c (a-4) 12 t true

theorem Scar.chip {tip : Bool} (s : Size a c) (f : Scar a c i P) (st : Stamp a c P n) (b : Flag)
    (h : on n b) (u : cleared n m b) (no : on n .p=false)
    (e : i=a-4 → (P (4*a-5) ↔ tip)) (l : 0<t) (r : t<c-2)
    (law : ChipLaw a c i m t tip) :
    Quiet a c P (3*a+t) := by
  have := s.width;have := s.offset;have := f.hi
  have d := atBound s b
  have j : atPoint a c b≤3*a := by
    cases b <;> simp [atPoint]
    rw [no] at h;contradiction
  have g := f.play s d.2.2
  let Q := duo a c P (atPoint a c b) (3*a+t)
  have v : ∀ z, z<4*a → (Q z ↔ cut a c P (atPoint a c b) z ∧ z≠3*a+t) := by
    intro z u; unfold Q duo;rw [cut];apply and_congr_right;intro _;unfold D;omega
  have w : ∀ z, z<4*a → z≠3*a+t → (Q z ↔ cut a c P (atPoint a c b) z) :=
    fun z l u=>(v z l).trans (and_iff_left u)
  apply refute (y:=atPoint a c b)
  apply And.right (a:=goodAt a c off (cut a c P (atPoint a c b)) (3*a+t))
  apply both (st.has _ h) (f.lowD _ (by omega) (by omega)) (by omega) (by omega) (by omega)
  apply law (P:=Q)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),f.lo,f.hi,f.odd,
    fun _ j l=>(w _ (by omega) (by omega)).mpr (g.fullB _ j l),
    fun _ j l=>(w _ (by omega) (by omega)).trans (g.fullC _ j l),
    fun _ j l k=>(w _ (by omega) (by omega)).mpr (g.fullD _ j l k)⟩,l,r,
    (st.after s b u).preserves (fun _ _ _ _=>w _ (by omega) (by omega)),?_,?_,
    fun _ p=>f.noE s (st.not .p no) _ p.1.1⟩
  · intro z l u;rw [v _ (by omega),and_iff_right (g.lowD _ l u)]
  intro x;unfold Q;rw [duoSame (by omega) (by omega) (by omega) (by omega),e x]


end
end NearPass.Index
