import NearLineMiddleProtectedTwoCuts
import NearLineMiddleAnchorLaw
import NearLineMiddleAnchorPenSpec
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

def CutOK (a b w : Nat) (P : Board) (x : Nat) :=
  1<x ∧ P (2*a+(x-1)) ∧ P (2*a+x) ∧ x≠w ∧ (x<b ∧ x%2=0 ∨ b+1<x)

structure Ret (a c b w : Nat) (P : Board) extends Frame a c P where
  roof : ∀ z, P z → z<3*a
  odd : b%2=1
  start : b<w
  top : w≤c-2
  eb : above a P%2=1
  last : ¬P (2*a-1)
  zero : P a
  origin : P (2*a)
  hold : P (a+b)
  bp : pairs P (a+1) (a+b)
  low : U a P w%2=0
  high : H a c P w%2=1
  split : ∀ i, 0<i → i≤k a c → T a P i%2=0 → i<k a c ∧ CutOK a b w P i
  even : F a c P%2=0
  strict : ∀ i, 0<i → Left a c P i → ∀ j, Right a c P j → i<j

theorem Ret.ec (s : Size a c) (f : Ret a c b w P) : L a c P%2=1 := by
  by_cases e : L a c P%2=1
  · exact e
  have j : 0<k a c := by have := s.width; unfold k; omega
  have := (f.split _ j (Nat.le_refl _) (show T a P (k a c)%2=0 by
    change L a c P%2=0; omega)).1
  omega

theorem Ret.free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (f : Ret a c b w P) :
    AFree a c P := by
  apply Hall.classify s ll hl f.toFrame _ (fun _ _ => noHigh f.zero)
  rintro i _ ⟨_,_,⟨_,_,_,m,o⟩|⟨_,_,_,l⟩⟩
  · exact m.2 0 (by omega) f.zero
  exact f.last l

theorem Ret.atZero (s : Size a c) (ll : LowLaw a c) (f : Ret a c b w P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd; have := f.start; have := f.top
  obtain ⟨i,v,m,o⟩ := shiftMin s (by omega) (by omega) f.odd f.bp f.hold
  exact oddZero s ll f.toFrame f.zero (by omega) (by omega) f.low f.high ⟨_,by omega,m,o⟩

theorem Ret.noOrigin (s : Size a c) (tl : TwoRowsLaw a c) (f : Ret a c b w P) :
    won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have n : above a (cut a c P (2*a))=above a P := cPop (by omega) (by omega)
  have := f.eb
  have e : F a c (cut a c P (2*a))=F a c P := cPop (by omega) (by omega)
  have := f.even
  intro loss
  rcases (tl ⟨f.toFrame.keep (by omega),fun z q => f.roof z q.1,
    survives f.zero (by omega) (by omega),fun p => p.2 (.inl rfl)⟩).mp loss with z|⟨_,_,_,_⟩
  · have := z.evenB; omega
  omega

theorem Ret.pairC (s : Size a c) (f : Ret a c b w P)
    (l : 2*a<i) (u : i<j) (v : j<3*a) (p : P i) (q : P j)
    (g : 2*a+k a c≤i ∨ (j<2*a+k a c ∧ j=i+1 ∧ pop P (2*a) j%2=0)) :
    Ret a c b w (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd; have := f.start; have := f.top
  have same : ∀ t, t≤2*a → (duo a c P i j t ↔ P t) :=
    fun z l => duoSame (by omega) (by omega) (by omega) (by omega)
  have eq : ∀ l r, r≤2*a → pop (duo a c P i j) l r=pop P l r :=
    fun l r h => popEq (fun t b u => same t (by omega))
  refine ⟨duoFrame f.toFrame (by omega) (by omega),fun i p => f.roof i p.1.1,f.odd,f.start,
    f.top,by unfold above; rw [eq _ _ (by omega)]; exact f.eb,fun p => f.last p.1.1,
    (same _ (by omega)).mpr f.zero,(same _ (by omega)).mpr f.origin,(same _ (by omega)).mpr f.hold,
    f.bp.byEq (by omega) (fun y d v => same _ (by omega)),
    by unfold U; rw [eq _ _ (by omega)]; exact f.low,
    by unfold H; rw [eq _ _ (by omega)]; exact f.high,
    ?_,?_,fun y u p z q => f.strict _ u ⟨p.1,p.2.1.1⟩ _ ⟨q.1,q.2.1.1⟩⟩
  · intro x h d e
    have m : T a P x%2=0 := by
      unfold T at *
      by_cases k' : 2*a+x≤i
      · rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))] at e
        exact e
      by_cases b' : j<2*a+x
      · have := duoCount (a:=a) (l:=2*a) (r:=2*a+x) p q (by omega) (by omega) (by omega)
          (by omega) b' (by omega) c; omega
      have u : j=2*a+x := by omega
      subst j; omega
    obtain ⟨k',r,p',q',n,w'⟩ := f.split x h d m
    have d1 : 2*a+x≠j := by
      intro tj; subst j
      have b := popDrop (Q:=duo a c P i (2*a+x)) (l:=2*a) (r:=2*a+x) (by omega) u p
        (fun z l u => (duoBefore (by omega) (by omega)).trans
          (and_congr_right (fun _ => and_iff_left (by omega))))
      unfold T at *; omega
    have d2 : 2*a+x≠i := by
      intro ti; subst i
      rcases g with g|⟨_,rfl,o⟩
      · omega
      rw [pop,ite_eq_left (show 2*a≤2*a+x by omega),bit1 p] at o; unfold T at m; omega
    have d3 : 2*a+(x-1)≠j := by
      intro tj; subst j
      rcases g with g|⟨_,_,o⟩
      · omega
      unfold T at m
      rw [show 2*a+x=2*a+(x-1)+1 by omega,pop,ite_eq_left (show 2*a≤2*a+(x-1) by omega),bit1 q] at m
      omega
    exact ⟨k',r,(duoSame (by omega) (by omega) (by omega) d3).mpr p',
      (duoSame (by omega) (by omega) d2 d1).mpr q',n,w'⟩
  rcases g with d|⟨d,_⟩
  · have n : F a c (duo a c P i j)+2=F a c P :=
      duoCount p q (by omega) d (by omega) (by omega) v (by omega) c
    have := f.even; omega
  unfold F; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
  exact f.even

end
end NearPass.Anchor.Pen
