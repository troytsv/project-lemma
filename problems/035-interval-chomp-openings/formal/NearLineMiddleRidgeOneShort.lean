import NearLineMiddleRidgeOneBase
import NearLineMiddleAnchorGapSpec
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Handles (a c : Nat) := ∀ {P x}, 2≤x → x<c-3 →
  (∀ i,i<c-2 → (P (2*a+i) ↔ i≠1 ∧ i≠x)) → Anchor.Gap.Handle a c P

theorem Cover.short (s : Size a c) (gl : Anchor.Gap.CenterLaw a c) (gh : Handles a c)
    (u : Cover a c P) (v : x<c-3) (p : P (2*a+x)) : ¬goodAt a c off P (2*a+x) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  have := (u.left _ (by omega) (by omega)).mp p
  let Q := duo a c P (2*a+x) (a+k a c)
  have near (z : Nat) (l : a≤z) (r : z<2*a) : Q z ↔ z≠a+k a c := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ l r)];omega
  have far (z : Nat) (l : 2*a≤z) (r : z<2*a+k a c) : Q z ↔ z≠2*a+1 ∧ z≠2*a+x := by
    unfold Q;rw [duoBefore (by omega) (by omega),u.left _ l r];omega
  have top (z : Nat) (t : Q z) : z<2*a+k a c := by
    have := t.2;unfold D at *
    by_cases j : z<3*a
    · omega
    have := u.high _ t.1.1 (by omega);omega
  have n (t : Nat) (l : c-2≤t) (r : t≤k a c) : T a Q t%2=0 ∨ t%2=1 := by
    have m := popDrop (P:=fun z=>z≠2*a+1) (Q:=Q) (x:=2*a+x)
      (by omega : 2*a≤2*a+x) (by omega : 2*a+x<2*a+t) (by omega) (fun _ h r=>far _ h (by omega))
    have g : pop (fun z=>z≠2*a+1) (2*a) (2*a+t)+1=2*a+t-2*a :=
      cutCount (x:=2*a+1) (by omega) (by omega) (fun _ _ _=>Iff.rfl)
    unfold T;omega
  intro t
  refine done (survives (u.row (a+k a c) (by omega) (by omega)) (by omega) (by omega))
    (show Loss a c off Q from ?_) t.2
  have f : Frame a c Q:=duoFrame u.toFrame (by omega) (by omega)
  by_cases j : x=0
  · refine Anchor.Pen.evenSep s (Table.double s) ⟨f,fun z p=>by have := top _ p;omega,
      (near _ (by omega) (by omega)).mpr (by omega),fun h=>by have := (far _ (by omega) (by omega)).mp h;omega⟩
      ?_ ?_ ?_ ?_
    · have t : above a Q+1=2*a-a:=cutCount (x:=a+k a c) (by omega) (by omega) near
      omega
    · change T a Q (k a c)%2=0;have := n (k a c) (by omega) (by omega);omega
    · unfold F;rw [pop0 (by intro z l r p;have:=top _ p;omega)]
    rintro i h y ⟨_,q⟩;have := top _ q;omega
  have g (i : Nat) (b : i<c-2) : Q (2*a+i) ↔ i≠1 ∧ i≠x := by
    rw [far _ (by omega) (by omega)];omega
  refine gl (l:=1) ⟨f,by omega,rfl,by omega,fun _ _=>(near _ (by omega) (by omega)).mpr (by omega),
    ?_,fun _ _ r=>near _ (by omega) r,fun _ _=>(g _ (by omega)).mpr (by omega),
    fun q=>((g _ (by omega)).mp q).1 rfl,by have := n (c-2) (by omega) (by omega);omega,
    fun _=>(g _ (by omega)).mpr (by omega),?_,top⟩ (fun _=>gh (by omega) v g)
  · intro z h r m;rw [near _ (by omega) (by omega),near _ (by omega) (by omega)];omega
  intro z h r m;rw [far _ (by omega) (by omega),far _ (by omega) (by omega)];omega

#print axioms Cover.short
end
end NearPass.Index
