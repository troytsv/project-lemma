import NearLineMiddleAnchorGapEmpty
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Node.fullLow (s : Size a c) (_f : Node a c l 0 P)
    (g : ∀ i,i<c-2 → P (a+i)) : pairs P (a+1) (a+(c-3)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  intro i b u _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤i)
  rw [Nat.add_assoc]
  exact iff_of_true (g _ (by omega)) (g _ (by omega))

theorem Center.node (s : Size a c) (f : Center a c l P) : Node a c l 0 P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.top
  refine ⟨f.toFrame,f.pos,f.odd,f.top,.inl rfl,fun i j=>f.low i (by omega),
    ?_,?_,fun z b u => f.high z (by omega) u,f.front,f.hole,f.even,fun _=>f.edge,f.extra,f.roof⟩
  · unfold U;rw [popfull (by
      intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
      exact f.low _ (by omega))];omega
  have n := f.mid.even (by omega)
  have d : pop P (a+k a c) (2*a)+1=2*a-(a+k a c) :=
    Spine.missingCount (i:=a+k a c) (by omega) (by omega) f.high
  unfold above
  rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega),
    popfull (r:=a+(c-2)) (by
      intro z l u;obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l;exact f.low _ (by omega)),
    Gap.add _ (l:=a+(c-2)) (j:=a+k a c) (by omega) (by omega)]
  omega

theorem center (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (_tl : TwoRowsLaw a c) (_ol : OriginLaw a c) : CenterLaw a c := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  intro l P f small
  apply play s ll hl hh sl pl (f.node s)
  · intro Q h g _ d;subst l
    obtain ⟨n,b⟩ := g.center (k a c) (by omega) (by omega) (by omega)
      (fun p => (f.high _ (by omega) (by omega)).mp p rfl) f.mid
    refine small rfl ⟨h.toFrame,h.pos,h.odd,h.top,
      fun y v => (g.low _ v).mpr (f.low _ v),b,?_,h.front,h.hole,h.even,h.edge rfl,h.extra,h.roof⟩ g.row
    intro z j v
    by_cases k' : z=a+k a c
    · subst z;exact iff_of_false n (by omega)
    exact h.high z (by omega) v
  intro Q h g;exact h.terminal s ll hl hh (Node.fullLow s h (fun i j=>(g.low i j).mpr (f.low i j)))

theorem front (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c)
    (g : Frame a c P) (n : 2≤x) (u : x<c-3)
    (b : ∀ i,i<a → (P (a+i) ↔ i≠c-2))
    (r : ∀ z,2*a≤z → (P z ↔ z<2*a+(c-2) ∧ z≠2*a+1 ∧ z≠2*a+x))
    (small : HandleFront a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have low : ∀ i,i<c-2 → P (a+i) := fun i v=>(b i (by omega)).mpr (by omega)
  have row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-2)) := by
    intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;rw [b _ (by omega)];omega
  have h : Node a c 1 0 P := by
    refine ⟨g,by omega,rfl,by omega,.inl rfl,fun j v=>low _ (by omega),?_,?_,?_,
      fun i v=>(r _ (by omega)).mpr (by omega),fun p=>by have := (r _ (by omega)).mp p;omega,?_,
      fun _ _=>(r _ (by omega)).mpr (by omega),?_,fun z p=>?_⟩
    · unfold U;rw [popfull (fun z l v => (row _ l (by omega)).mpr (by omega))];omega
    · have n : above a P+1=2*a-a := Spine.missingCount (i:=a+(c-2)) (by omega) (by omega) row
      omega
    · intro z v m;rw [row _ (by omega) m];omega
    · have v : pop P (2*a) (2*a+x)+1=2*a+x-2*a :=
        Spine.missingCount (i:=2*a+1) (by omega) (by omega)
          (by intro z l v; rw [r _ l];omega)
      have w : pop P (2*a+x) (2*a+(c-2))+1=2*a+(c-2)-(2*a+x) :=
        Spine.missingCount (i:=2*a+x) (by omega) (by omega)
          (by intro z l v;rw [r _ (by omega)];omega)
      unfold T;rw [Gap.add _ (j:=2*a+x) (by omega) (by omega)];omega
    · intro i l v o;rw [r _ (by omega),r _ (by omega)];omega
    by_cases j : z<2*a
    · omega
    have := (r z (by omega)).mp p;omega
  refine play s ll hl hh sl pl h ?_ ?_
  · intro Q f t _ _
    exact small f.toFrame (fun i j=>(t.low _ j).mpr (low i j)) f.eb
      (fun z b v=>(f.high _ b v).mpr (by omega)) t.row f.roof
  intro Q f t;exact f.terminal s ll hl hh (Node.fullLow s f (fun i j=>(t.low _ j).mpr (low i j)))

#print axioms center

end
end NearPass.Anchor.Gap
