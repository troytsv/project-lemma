import NearLineMiddleAnchorGapHollowClose
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem penEnd (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Hinge.Split a c r P) (g : Hinge.Shifted a c P) (one : P (2*a+k a c+1))
    (d : 3≤r) (gap : ¬P (2*a+(c-3))) :
    ¬goodAt a c off P (2*a+1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd;have := f.top
  let Q := duo a c P (2*a+1) (2*a-2)
  have eq : ∀ z,2*a≤z → z<3*a-2 → (Q z ↔ P z ∧ z≠2*a+1) := by
    intro z l u;unfold Q;rw [duoBefore (by omega) (by omega)]
    exact and_congr_right (fun _=>and_iff_left (by omega))
  have upper : ∀ z,Q z → z<3*a-4 := by
    intro z q
    have := f.bound z q.1.1;have b:=q.2;unfold D at b
    have n : z≠3*a-4 := fun e=>g.empty (e ▸ q.1.1)
    have n' : z≠3*a-3 := fun e=>g.next (e ▸ q.1.1)
    omega
  have B : ∀ z,a≤z → z<2*a → (Q z ↔ z≠2*a-2) := by
    intro z l v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (g.full one _ (by omega))];omega
  have A := duoFrame (x:=2*a+1) (y:=2*a-2) f.toFrame (by omega) (by omega)
  have high : pairs Q (2*a+k a c+1) (3*a) := by
    intro z b u o
    by_cases j : z<3*a-4
    · rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),g.block _ b j o]
      exact and_congr_right (fun _=>by omega)
    exact iff_of_false (fun p=>by have := upper _ p;omega) (fun p=>by have := upper _ p;omega)
  have cp : pairs Q (2*a+(r+1)) (2*a+k a c) := f.cp.byEq (by omega)
    (fun z l u=>(eq _ (by omega) (by omega)).trans (and_iff_left (by omega)))
  intro ok
  have bp : P (2*a-2) := by rw [show 2*a-2=a+(a-2) by omega];exact g.full one _ (by omega)
  apply done (survives bp (by omega) (by omega)) _ ok.2
  change Loss a c off Q
  by_cases j : r=c-3
  · apply Pen.quiet s ll hl hh sl tl ol (l:=1)
    refine ⟨⟨A,by omega,by omega,rfl,fun i u=>B _ (by omega) (by omega),?_⟩,?_,
      fun p=>False.elim (gap p.1.1),fun _ p=>by have := upper _ p;omega,
      fun z p=>by have := upper _ p;omega⟩
    · intro i u;rw [eq _ (by omega) (by omega),and_iff_right (f.cols _ (by omega))];omega
    have h := high.even (by omega)
    have t := cp.even (by omega)
    have g' : pop Q (2*a+(c-3)) (2*a+(r+1))=0 :=
      pop0 (by intro z l u p;exact gap (by rw [show 2*a+(c-3)=z by omega];exact p.1.1))
    rw [Gap.add _ (j:=2*a+(r+1)) (by omega) (by omega),
      Gap.add _ (l:=2*a+(r+1)) (j:=2*a+k a c) (by omega) (by omega),
      Gap.add _ (l:=2*a+k a c) (j:=2*a+k a c+1) (by omega) (by omega),
      pop0 (l:=2*a+k a c) (by intro z l u p;exact g.zero (by rw [show 2*a+k a c=z by omega];exact p.1.1))]
    rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),
      pop0 (l:=3*a-2) (fun z b u p=>by have := upper _ p;omega)] at h
    omega
  apply hollow s ll hl hh sl tl ol (r:=r)
  refine ⟨A,⟨d,by omega,f.odd,?_,fun p=>f.gap p.1.1,cp,fun p=>g.zero p.1.1,high⟩,upper,B,
    (eq _ (by omega) (by omega)).mpr ⟨f.cols 0 (by omega),by omega⟩,
    fun p=>p.1.2 (.inl rfl),(eq _ (by omega) (by omega)).mpr ⟨f.cols 2 (by omega),by omega⟩,
    fun p=>gap p.1.1⟩
  intro z l u o;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
  rw [Nat.add_assoc,eq _ (by omega) (by omega),eq _ (by omega) (by omega),
    and_iff_right (f.cols _ (by omega)),and_iff_right (f.cols _ (by omega))]
  omega

end
end NearPass.Anchor.Gap
