import NearLineMiddleAnchorPenTrail
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Trail.back (s : Size a c) (f : Trail a c l t P)
    (d : 0<x) (v : x≤t) (k' : x<y) (r : y≤k a c+t)
    (old : T a P x%2=1)
    (window : (w=t ∧ ((x=t ∧ y<k a c+t) ∨ y<t)) ∨ (w=x+1 ∧ x%2=0 ∧ x<t ∧ y=k a c+t))
    (pick : (b=l ∧ (l+1≤x ∨ x%2=1 ∧ y=x+1 ∧ y<l)) ∨
      (b=1 ∧ 1<x ∧ ¬P (2*a+1)))
    (even : F a c (duo a c P (a+x) (a+y))%2=0) :
    Ret a c b w (duo a c P (a+x) (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  let Q := duo a c P (a+x) (a+y)
  change Ret a c b w Q
  have p := f.get s (z:=a+x) (by omega) (by omega)
  have q := f.get s (z:=a+y) (by omega) (by omega)
  have same : ∀ z, a≤z → z<2*a → (Q z ↔ z≤a+k a c+t ∧ z≠a+x ∧ z≠a+y) := by
    intro z l u;unfold Q; rw [duoBefore (by omega) (by omega),f.row _ l u]
  have near : ∀ z, 2*a≤z → z<2*a+k a c → (Q z ↔ P z ∧ z<2*a+x) := by
    intro z l u; unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D; omega
  have e : above a Q+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s
  refine ⟨duoFrame f.toFrame (by omega) (by omega),fun z p => f.roof s z p.1.1,
    by omega,by omega,by omega,by omega,fun p => f.last s p.1.1,
    (same _ (by omega) (by omega)).mpr (by omega),
    (near _ (by omega) (by omega)).mpr ⟨f.origin,by omega⟩,
    (same _ (by omega) (by omega)).mpr (by omega),
    ?_,?_,?_,?_,even,?_⟩
  · intro i j v n; rw [same _ (by omega) (by omega),same _ (by omega) (by omega)];omega
  · have h : U a P w=w := by
      unfold U; rw [popfull (fun z l u => f.get s l (by omega))]; omega
    rcases window with ⟨e',⟨j,k⟩|k⟩|⟨e',o,t,k⟩
    · unfold U;rw [popEq (Q:=P) (fun z l u => duoSame (by omega) (by omega) (by omega) (by omega))]
      unfold U at h;omega
    · have n : U a Q w+2=U a P w :=
        duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
      omega
    have n : U a Q w+1=U a P w := popDrop (by omega) (by omega) p (fun z b u =>
      (duoBefore (by omega) (by omega)).trans (and_congr_right (fun _ => and_iff_left (by omega))))
    omega
  · unfold H
    rcases window with ⟨d,n⟩|⟨e',o,t',k''⟩
    · rw [popSingle (x:=a+k a c+t) (by omega) (by omega)
        ((same _ (by omega) (by omega)).mpr (by omega))
        (fun z l u p => by have := (same z (by omega) u).mp p;omega)]
    rw [Gap.add _ (j:=a+k a c+t) (by omega) (by omega),
      popfull (r:=a+k a c+t) (fun z l u => (same z (by omega) (by omega)).mpr (by omega)),
      pop0 (l:=a+k a c+t) (fun z l u p => by have := (same z (by omega) u).mp p;omega)]
    omega
  · intro i v u g
    have h : i<x := by
      by_cases z : i<x
      · exact z
      unfold T at g old
      rw [Gap.add _ (j:=2*a+x) (by omega) (by omega),
        pop0 (l:=2*a+x) (by intro z j l p; have := (near z (by omega) (by omega)).mp p; omega),
        popEq (Q:=P) (fun z l r => (near z l (by omega)).trans (and_iff_left r))] at g
      omega
    unfold T at g
    rw [popEq (Q:=P) (fun z l r => (near z l (by omega)).trans (and_iff_left (by omega)))] at g
    obtain ⟨_,⟨j,p,q,r,n⟩,_⟩ := f.split v (by omega) g
    refine ⟨by omega,j,(near _ (by omega) (by omega)).mpr ⟨p,by omega⟩,
      (near _ (by omega) (by omega)).mpr ⟨q,by omega⟩,by omega,?_⟩
    rcases pick with ⟨rfl,_⟩|⟨b',h',m⟩
    · exact n
    exact .inr (by by_cases g : i=2; exact False.elim (m (by rwa [show 2*a+1=2*a+(i-1) by omega]));omega)
  intro i _ p j q
  have := (near _ (by omega) (by have := p.1;omega)).mp p.2
  have d := q.2.1.2;unfold D at d;omega


end
end NearPass.Anchor.Pen
