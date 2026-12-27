import NearLineMiddleAnchorGapEdge
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Branch.hit (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Branch a c h P) (d : 4<h)
    (b : a+3≤i) (t : i<2*a-1) (p : P i)
    (n : i≠a+(c-3)) (little : h=c-4 → a+k a c+2≤i → 2*a-3≤i) :
    won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  obtain ⟨j,l,u,e,m⟩ : ∃ j,a+3≤j ∧ j≤a+4 ∧ i≠j ∧ min i j=a+3 := by
    by_cases g : i=a+3
    · exact ⟨a+4,by omega,by omega,by omega,by omega⟩
    exact ⟨a+3,by omega,by omega,g,by omega⟩
  have q : P j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤j by omega)
    exact (f.edge _ (by omega)).mpr (by omega)
  let Q := duo a c P i j
  have B : ∀ z,z<2*a → z≠i → z≠j → P z → Q z :=
    fun z v w g r=>(duoSame (by omega) (by omega) w g).mpr r
  have twin : Twin a c 2 Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega), B _ (by omega) (by omega) (by omega) (f.b0 s),
      B _ (by omega) (by omega) (by omega) (f.b1 s),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c2,?_⟩
    intro z w l
    have h := f.roof _ w.1.1
    have n : z≠2*a+1 := fun g=>f.c1 (g ▸ w.1.1)
    have g := w.1.2; have k := w.2; unfold D at g k;omega
  have b2 := B _ (by omega) (by omega) (by omega) (f.b2 s)
  have edge := B _ (by omega) (by omega) (by omega) ((f.edge (c-3) (by omega)).mpr (by omega))
  have last' := B _ (by omega) (by omega) (by omega) f.last
  have eb : above a Q+2=above a P := duoCount p q e (by omega) (by omega) (by omega) (by omega) (by omega) c
  have ht : H a c Q 2+(if a+k a c+2≤i then 1 else 0)=H a c P 2 := by
    split
    · exact popDrop (by omega) (by omega) p (fun z l r =>
        (duoBefore (by omega) (by omega)).trans (and_congr_right (fun _ => and_iff_left (by omega))))
    unfold H; rw [Nat.add_zero,popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
  have tail : ∀ z,2*a-2≤z → z<2*a-1 → ¬Q z :=
    fun z l v r=>f.pen (by rw [show 2*a-2=z by omega];exact r.1.1)
  apply done (survives q e.symm (by omega))
  change Loss a c off Q
  by_cases r : H a c Q 2%2=0
  · obtain ⟨x,g,w,s',m⟩:=Pen.swing s last' (by omega) (by omega) edge (fun z b u=>tail z (by omega) u)
    exact sl.two twin (by omega) b2 last' r g w s' m
  by_cases hs : h=c-4
  · have := f.regular hs
    have top : i=2*a-3 := by
      have ne : i≠2*a-2 := fun t=>f.pen (t ▸ p)
      have := little hs;split at ht <;> omega
    apply finalRoom s ll hl hh sl
    refine ⟨twin,by omega,b2,last',by omega,B _ (by omega) (by omega) (by omega) f.spare,
      ?_,c-5,c-3,by omega,by omega,by omega,
      B _ (by omega) (by omega) (by omega) ((f.edge _ (by omega)).mpr (by omega)),edge⟩
    intro z l v w;have := w.1.2;unfold D at this;exact tail z (by omega) v w
  have := f.many (by omega)
  have many : 3≤H a c Q 2 := by split at ht <;> omega
  by_cases ip : i<a+(c-3)
  · have g : U a Q (c-3)+2=U a P (c-3) :=
      duoCount p q e (by omega) (by omega) (by omega) (by omega) (by omega) c
    have := f.shortB s
    exact Anchor.pen s ll hl hh sl ⟨twin,by omega,b2,edge,last',by omega,
      Pen.singleton s (by omega) last' (fun z b u=>tail z (by omega) u),by omega,
      B _ (by omega) (by omega) (by omega) f.spare,by omega⟩
  refine room s ll hl hh sl ⟨twin,by omega,b2,last',by omega,many,tail,?_,
    c-4,c-3,by omega,by omega,by omega,
    B _ (by omega) (by omega) (by omega) ((f.edge _ (by omega)).mpr (by omega)),edge⟩
  by_cases at1 : i=a+k a c+1
  · have t : H a c P 2%2=1 := by split at ht <;> omega
    exact ⟨_,by omega,by omega,B _ (by omega) (by omega) (by omega) (f.extra t)⟩
  exact ⟨_,by omega,by omega,B _ (by omega) (by omega) (by omega) f.spare⟩

end
end NearPass.Anchor.Gap
