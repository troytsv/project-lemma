import NearLineMiddleAnchorGapRiver
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem River.reply (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : River a c h e P) (pos : 0<l) (u : l<h) (odd : l%2=1)
    (m : v=0 ∧ 1<l ∨ v=2 ∧ l=1 ∧ ¬P (2*a+k a c) ∧ ¬P (2*a+k a c+1)) :
    ¬goodAt a c off P (2*a+l) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.odd;have := f.stock.stop;have := f.stock.odd
  have vb : v=0 ∨ v=2 := by rcases m with m|m; all_goals omega
  let Q := duo a c P (2*a+l) (a+k a c+v)
  have eq : ∀ z,z<2*a+k a c → z≠2*a+l → z≠a+k a c+v → (Q z ↔ P z) :=
    fun z b d g=>duoSame (by omega) (by omega) d g
  have row : ∀ z, z<a+(c-2) → (Q z ↔ P z) := fun z b=>eq _ (by omega) (by omega) (by omega)
  have q := f.stock.high (a+k a c+v) (by omega) (by omega)
  have p := survives (a:=a) (c:=c) (x:=2*a+l) q (by omega) (by omega)
  have e1 := f.eb s;have e2 := f.cc s
  have eb : above a Q+1=above a P := by
    have b : above a (cut a c P (2*a+l))=above a P := cPop (by omega) (.inr (by omega))
    rw [← b];exact dPop (by omega) (by omega) (by omega) p
  have ec : T a Q (c-2)+1=T a P (c-2) := by
    unfold T Q duo;rw [cPop (by omega) (.inl (by omega))]
    exact dPop (by omega) (by omega) (by omega) (f.cols _ u)
  have n : Node a c l v Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega),pos,odd,by omega,?_,
      fun i t=>(row _ (by omega)).mpr (f.left _ (by omega)),?_,by omega,?_,
      fun i t=>(eq _ (by omega) (by omega) (by omega)).mpr (f.cols _ (by omega)),
      fun p=>p.1.2 (.inl rfl),by omega,?_,?_,?_⟩
    · rcases m with z|z
      · exact .inl z.1
      exact .inr ⟨z.1,z.2.1,(eq _ (by omega) (by omega) (by omega)).mpr (f.cols _ (by omega))⟩
    · unfold U;rw [popEq (Q:=P) (fun z _ t=>row z t)];exact f.bp s
    · intro z b t
      exact ⟨fun w d=>w.2 (.inl d.symm),fun d=>(eq _ (by omega) (by omega) d).mpr
        (f.stock.high _ (by omega) t)⟩
    · intro d w;rcases m with m|m;all_goals omega
    · exact (f.cp.sub (by omega) (Nat.le_refl _) (by omega)).byEq (by omega)
        (fun z b t=>eq _ t (by omega) (by omega))
    intro z p
    have := f.roof _ p.1.1;have d := p.2;unfold D at d
    rcases m with m|⟨_,_,r,t⟩
    · omega
    have n : z≠2*a+k a c := fun e=>r (e ▸ p.1.1)
    have n' : z≠2*a+k a c+1 := fun e=>t (e ▸ p.1.1)
    omega
  have crown : Crown a c h e l v Q :=
    ⟨f.odd,f.top,u,f.stock.stop,f.stock.odd,(row _ (by omega)).mpr f.stock.edge,
      (f.pairsB s).byEq (by omega) (fun _ _ d=>row _ (by omega)),
      f.stock.aligned.byEq (by omega) (fun _ _ d=>row _ d),
      fun i d w=>(eq _ (by omega) (by omega) (by omega)).mpr (f.cols _ d),fun p=>f.gap p.1.1,
      (f.cp.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega)
        (fun _ d w=>eq _ (by omega) (by omega) (by omega))⟩
  intro good;apply done p _ good.2
  apply play s ll hl hh sl pl n
  · intro _ _ _ d w;rcases m with m|m; all_goals omega
  intro R g b;exact (crown.copy s b).base s ll hl hh tl ol g

end
end NearPass.Anchor.Gap
