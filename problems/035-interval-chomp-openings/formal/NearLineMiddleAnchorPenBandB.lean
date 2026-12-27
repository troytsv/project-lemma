import NearLineMiddleAnchorPenBand
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Link.lower (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Link a c l x y P) (g : x%2=0) (d : x<l)
    (h : y=c-4 ∨ c-2≤y) : Loss a c off (duo a c P (a+x) (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have := f.cap;have := f.lo;have := f.order;have := f.meet
  let Q := duo a c P (a+x) (a+y)
  have b := f.toShell.get (z:=a+x) (by omega) (by omega) (by omega)
  have p := f.toShell.get (z:=a+y) (by omega) (by omega) (by omega)
  have n : above a Q+2=above a P := duoCount b p (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have e := f.toShell.eb s
  have u : U a P (c-2)=c-2 := by
    unfold U;rw [popfull (fun z j v=>f.toShell.get j (by omega) (by omega))];omega
  have j : U a P (c-3)=c-3 := by
    unfold U;rw [popfull (fun z j v=>f.toShell.get j (by omega) (by omega))];omega
  obtain ⟨t,r,v,m⟩ : ∃ t, c-3≤t ∧ t≤c-2 ∧ U a Q t%2=0 := by
    rcases h with g|g
    · have e : U a Q (c-2)+2=U a P (c-2) := duoCount b p (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) c
      exact ⟨c-2,by omega,by omega,by omega⟩
    have e : U a Q (c-3)+1=U a P (c-3) := popDrop (by omega) (by omega) b
      (fun z l v => (duoBefore (by omega) (by omega)).trans
        (and_congr_right (fun _ => and_iff_left (by omega))))
    exact ⟨c-3,by omega,by omega,by omega⟩
  have last : Q (2*a-1) := (f.cols s _ (by omega) (by omega)).mpr (by omega)
  apply anchor s ll hl hh (P:=Q) (x:=x) (r:=x) (t:=t)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),f.lo,by omega,g,by omega,g,by omega,
    fun p => p.1.2 (.inl rfl),?_,?_⟩,by omega,by omega,v,last,m,
    singleton s v last (fun z l r p => by have := (f.cols s z (by omega) (by omega)).mp p;omega),?_⟩
  · intro z b r e;unfold Q;rw [f.cols s _ b (by omega),f.cols s _ (by omega) (by omega)];omega
  · intro z b; unfold Q;rw [f.clip s _ b]
    exact ⟨And.left,fun r => ⟨r,(f.toShell.atC b (by omega)).mpr (by omega)⟩⟩
  by_cases u : H a c Q x=0
  · exact False.elim (popVoid u (by omega) (by omega) last)
  by_cases q : H a c Q x=1
  · have := LowC.oneAt last (l:=a+k a c+x) (r:=2*a) (by omega) (by omega) (by omega)
      (by omega) q (show Q (2*a-3) from (f.cols s _ (by omega) (by omega)).mpr (by omega))
    omega
  omega

theorem Shell.early (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Shell a c l P) (d : 0<x) (v : x<c-3) (p : P (a+x)) :
    won a c (cut a c P (a+x)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  by_cases e : T a P x%2=1
  · have h : U a P (c-2)%2=0 := by
      unfold U;rw [popfull (fun z j v=>f.get j (by omega) (by omega))];omega
    exact LowC.hitLow s ll f.toFrame h (by omega)
      (Guarded.lastH s (f.get (by omega) (by omega) (by omega)))
      (f.get (by omega) (by omega) (by omega)) (by omega) p
      (f.get (by omega) (by omega) (by omega)) ((f.atC (by omega) (by omega)).mpr (by omega)) (.inr e)
  have mode : x<l ∧ x%2=0 ∨ l<x ∧ x%2=1 := by
    by_cases w : x≤l
    · unfold T at e;rw [popfull (fun z j v => (f.atC j (by omega)).mpr (by omega))] at e;omega
    have n : T a P x+1=2*a+x-2*a :=
      Spine.missingCount (i:=2*a+l) (by omega) (by omega) (fun _ l r => f.atC l (by omega))
    omega
  obtain ⟨y,j,n⟩ : ∃ y, (y=c-4 ∨ y=c-2) ∧ (k a c+y=a-3 → ¬P (3*a-3)) := by
    by_cases q : P (3*a-3)
    · exact ⟨c-2,.inr rfl,by omega⟩
    exact ⟨c-4,.inl rfl,fun _ => q⟩
  have b : Link a c l x y P := ⟨f,by omega,by omega,by omega,by omega,by omega,by omega,n⟩
  apply done (survives (f.get (z:=a+y) (by omega) (by omega) (by omega)) (by omega) (by omega))
  rcases mode with ⟨d,g⟩|⟨d,g⟩
  · exact b.lower s ll hl hh g d (by omega)
  exact b.tiny s ll hl hh sl tl ol d (by omega) g (by omega)


end
end NearPass.Anchor.Pen
