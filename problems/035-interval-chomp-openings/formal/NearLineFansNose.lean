import NearLineFansEnds
import NearLineMiddleAnchorPenSpec
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Band

/-- The only new C1 exit, from mask ZY. -/
structure Nose (a c : Nat) (P : Board) : Prop extends Frame a c P where
  row : ∀ z,a≤z → z<2*a → P z
  face : ∀ z,2*a≤z → (P z ↔ z<3*a-2 ∧ z≠2*a+1 ∧ z≠2*a+(2*c-3))

def NoseLaw (a c : Nat) := ∀ {P}, Nose a c P → Loss a c off P

namespace Line

theorem notch (h : Line a c n P) (s : Size a c) (g : NoseLaw a c) (e : n=19) :
    ¬goodAt a c off P (2*a+1) := by
  have :=s.width;have :=s.offset
  have q:=(h.last s).2.1.mpr (by omega : n=31 ∨ n=19 ∨ n=22)
  refine stop (y:=3*a-2) ⟨⟨q,by unfold D;omega⟩,
    g (P:=duo a c P (2*a+1) (3*a-2)) ⟨duoFrame h.toFrame (by omega) (by omega),?_,?_⟩⟩
  · exact fun _ l u=>⟨⟨h.row _ l u,by unfold D;omega⟩,by unfold D;omega⟩
  intro z l
  by_cases v:z<3*a-3
  · rw [duoBefore (by omega) (by omega),h.third _ l v];omega
  by_cases z0:z=3*a-3
  · exact iff_of_true ⟨⟨(show z=3*a-3 from z0).symm ▸ (h.last s).1.mpr (by omega),
      by unfold D;omega⟩,by unfold D;omega⟩ (by omega)
  apply iff_of_false _ (by omega)
  intro p
  have d:=p.1.2;have b:=p.2;unfold D at d b
  have :=h.top _ p.1.1
  have r :=(h.edge _ (by omega) (by omega)).mp p.1.1
  unfold tag at r;omega

theorem pen (h : Line a c n P) (s : Size a c) (pr : Anchor.Pen.Law a c)
    (no : ¬P (3*a-3)) (o : ¬P (3*a)) :
    ¬goodAt a c off P (2*a+1) := by
  have :=s.width;have :=s.offset;have :=s.even;have kk:k a c=a+1-c:=rfl
  let Q:=duo a c P (2*a+1) (2*a-2)
  have face : ∀ z,2*a≤z → (Q z ↔ z<3*a-3 ∧ z≠2*a+1 ∧ z≠2*a+(2*c-3)) := by
    intro z l
    by_cases v:z<3*a-3
    · unfold Q;rw [duoBefore (by omega) (by omega),h.third _ l v];omega
    apply iff_of_false _ (by omega)
    intro p
    have d:=p.1.2;have b:=p.2;unfold D at d b
    have :=h.top _ p.1.1
    rcases (show z=3*a-3 ∨ z=3*a by omega) with rfl|rfl
    · exact no p.1.1
    exact o p.1.1
  refine stop (y:=2*a-2) ⟨⟨h.row _ (by omega) (by omega),by unfold D;omega⟩,
    pr.quiet (P:=Q) (l:=1) ⟨⟨duoFrame h.toFrame (by omega) (by omega),by omega,by omega,rfl,?_,?_⟩,?_,
      fun _=>(face _ (by omega)).mpr (by omega),fun _ _=>(face _ (by omega)).mpr (by omega),?_⟩⟩
  · intro i l
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (h.row _ (by omega) (by omega))];omega
  · intro i l;rw [face _ (by omega)];omega
  · have :=cutCount (x:=2*a+(2*c-3)) (P:=Q) (l:=2*a+(c-3)) (r:=3*a-3)
      (by omega) (by omega) (fun z l u=>(face _ (by omega)).trans (by omega))
    rw [Gap.add _ (j:=3*a-3) (by omega) (by omega),
      pop0 (l:=3*a-3) (by intro z l u p;have :=(face _ (by omega)).mp p;omega)]
    omega
  intro z p
  by_cases t:2*a≤z
  · have :=(face z t).mp p;omega
  omega

theorem nearC (h : Line a c n P) (s : Size a c) (g : NoseLaw a c)
    (pr : Anchor.Pen.Law a c) (cl : LowCLaw a c) (v : t<c-2) :
    ¬goodAt a c off P (2*a+t) := by
  by_cases u:t≠1 ∨ P (3*a)
  · exact h.shallow s cl v u
  have e:t=1:=Classical.byContradiction (fun q=>u (.inl q))
  have o:¬P (3*a):=fun b=>u (.inr b)
  subst t
  by_cases l:n=19
  · exact h.notch s g l
  have b:=mt (h.last s).2.2.2.mpr o
  exact h.pen s pr (mt (h.last s).1.mp (by omega)) o

end Line

end
end NearPass.Fans
