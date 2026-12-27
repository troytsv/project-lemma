import CoastPassLagSpan
namespace Screen.Coast.Narrow.Tandem
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {u v w : Nat}

theorem Strip.center (sz : Bounds a c k n) (h : Strip a c k n i j u v w P)
    (x : Nat) (l : 1≤x) (b : x≤a) (p : P (3*a+x))
    (r : x≤2 ∨ w≤x+1 ∧ x≤k+v+1) : ¬goodAt a c off P (3*a+x) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have :=h.ul;have :=h.un;have :=h.vn;have :=h.wn;have :=h.uo;have :=h.ve;have :=h.we
  have :=h.l;have :=h.m;have :=h.r;have :=h.o;have :=h.e
  obtain ⟨y,t,q⟩ : ∃ y, ((x≤2 ∧ y=n+1) ∨ (w≤x+1 ∧ x≤k+v+1 ∧ y=2)) ∧ P (3*a+y) := by
    rcases r with g|g
    · exact ⟨_,.inl ⟨g,rfl⟩,h.mid _ (by omega) (by omega)⟩
    exact ⟨_,.inr ⟨g.1,g.2,rfl⟩,h.q2⟩
  apply Answer.reject (y:=3*a+y)
  refine ⟨p,⟨q,by unfold D;omega⟩,?_⟩
  refine bare sz (CrestPass.kept sz.toSize h.f (by omega) (by omega))
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.d c) ?_
  · intro z e
    apply Nat.le_of_not_gt;intro v
    have w':=(h.topShape sz z v).mp e.1.1
    have a':=e.1.2;have b':=e.2;unfold D at a' b';omega
  · by_cases d : x=1
    · right
      exact ⟨fun g=>⟨⟨(h.same sz).mp g.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
        fun g=>⟨⟨(h.same sz).mpr g.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
    exact .inl ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩
  apply maxTwo (i:=x) (j:=y)
  intro z l u d;apply Classical.byContradiction;intro h'
  exact d ⟨⟨h.mid z l (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Strip.cross (sz : Bounds a c k n) (h : Strip a c k n i j u v w P)
    (x y : Nat) (l : 4*a+2≤x) (r : x<4*a+u)
    (b : 4*a+k+v<y) (t : y<4*a+k+w) :
    Loss a c off (duo a c P x y) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have :=h.ul;have :=h.un;have :=h.vn;have :=h.wn;have :=h.uo;have :=h.ve;have :=h.we
  have :=h.l;have :=h.m;have :=h.r;have :=h.o;have :=h.e
  have p := (h.topShape sz x (by omega)).mpr (.inl ⟨l,r⟩)
  have q := (h.topShape sz y (by omega)).mpr (.inr ⟨b,t⟩)
  obtain ⟨keep,drop,_⟩:=upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q (by omega) c
  refine bothEven sz (CrestPass.kept sz.toSize h.f (by omega) (by omega))
    ((keep _ (by omega)).mpr h.q0) ((keep _ (by omega)).mpr h.q1)
    (by rw [keep _ (by omega),keep _ (by omega)];exact h.same sz) ?_ ?_ ?_ ?_
    (fun z l u=>(keep _ (by omega)).mpr (h.mid z l u))
    ⟨i,by omega,h.m,fun g=>h.high g.1.1⟩
  · intro z g
    by_cases e : z≤4*a
    · exact .inl e
    have :=(h.topShape sz z (by omega)).mp g.1.1;omega
  · have d:=popDrop (Q:=duo a c P x y) l (by omega : x<4*a+n+1) p (by
      intro z l u;rw [drop _ (by omega)];exact and_congr_right fun _=>by omega)
    rw [stripCount P (by omega : 4*a+2≤4*a+2) (by omega : 4*a+2≤4*a+u) (by omega)
      (by intro z l u;rw [h.topShape sz z (by omega)];omega)] at d
    omega
  · have d:=popDrop (Q:=duo a c P x y) (by omega : 4*a+k+1≤y) (by omega : y<5*a+1) q (by
      intro z l u;rw [drop _ (by omega)];exact and_congr_right fun _=>by omega)
    rw [stripCount P (by omega : 4*a+k+1≤4*a+k+v+1) (by omega : 4*a+k+v+1≤4*a+k+w) (by omega)
      (by intro z l u;rw [h.topShape sz z (by omega)];omega)] at d
    omega
  rw [popEq (Q:=CrestPass.hole a P)]
  · exact h.d
  intro z l u;unfold CrestPass.hole;rw [keep _ (by omega)]

#print axioms Strip.center
#print axioms Strip.cross
end
end Screen.Coast.Narrow.Tandem
