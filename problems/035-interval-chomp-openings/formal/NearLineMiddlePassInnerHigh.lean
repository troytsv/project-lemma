import NearLineMiddlePassInnerMoves
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500



theorem InnerC.lastB (s : Size a c) (f : InnerC a c l P) : goodAt a c off (cut a c P (2*a-1)) (a+1) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have := f.hi
  have kk : k a c=a+1-c := rfl
  let Q := duo a c P (2*a-1) (a+1)
  have b : ∀ z, a≤z → z<2*a → (Q z ↔ z≠2*a-1 ∧ z≠a+1) := by
    intro z j t;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.row _ j t)]
  have lo:=f.lo
  have w : ∀ z, 2*a≤z → (Q z ↔ z=2*a ∨ 2*a+k a c+1≤z ∧ z<3*a-1 ∧ P z) := by
    intro z j;unfold Q;rw [duoEq];unfold D
    have :=(f.left (2*a) (by omega) (by omega)).mpr (by omega)
    by_cases d:z=2*a
    · subst z;rw [and_iff_right this];omega
    exact ⟨fun p=>.inr ⟨by omega,by omega,p.1⟩,fun p=>by rcases p with e|⟨_,_,q⟩;omega;exact ⟨q,by omega,by omega⟩⟩
  have y : above a Q+2=above a P :=
    duoCount (a:=a) (f.row _ (by omega) (by omega)) (f.row _ (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := show above a P=2*a-a from popfull f.row
  refine ⟨survives (f.row _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply (Table.origin s).odd (P:=Q) (b:=2) _ (by omega) _ _ rfl
  · refine ⟨duoFrame f.toFrame (by omega) (by omega),
      (b _ (by omega) (by omega)).mpr (by omega),
      fun p=>by have := (b _ (by omega) (by omega)).mp p;omega,
      (w _ (by omega)).mpr (by omega),?_,?_⟩
    · intro z p;by_cases t : 2*a≤z
      · have := (w _ t).mp p;omega
      omega
    exact fun _ p j=>by have := (w _ (by omega)).mp p;omega
  · have e : F a c Q+1=pop P (2*a+k a c) (3*a-1) := by
      unfold F
      rw [Gap.add _ (j:=3*a-1) (by omega) (by omega),pop0 (l:=3*a-1)
        (by intro z j t p;have :=(w _ (by omega)).mp p;omega),Nat.add_zero]
      exact popDrop (by omega) (by omega) f.zero (by
        intro z j r;rw [w _ (by omega)]
        exact ⟨fun q=>by rcases q with h|h;omega;exact ⟨h.2.2,by omega⟩,fun q=>.inr ⟨by omega,r,q.1⟩⟩)
    have :=f.tail;omega
  refine ⟨survives ((b _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  intro t l p;have := (b _ (by omega) (by omega)).mp p.1
  exact p.2 (.inl (by omega))


theorem InnerC.highB (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (u : InnerC a c l P) (b : c-2≤i) (v : i≤a-3) (h : i=c-1 → ¬P (3*a+1)) :
    won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q : Board := fun z=>P z ∧ (z<2*a+k a c ∨ 3*a≤z ∧ z<3*a+(l-1))
  have f : Ledge a c l Q:=u.reduced s
  have eq (j : Nat) (g : c-2≤j) (r : j≤k a c) : cut a c P (a+j)=cut a c Q (a+j) := by
    funext z;apply propext
    refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
    have := u.limit _ p.1;have :=p.2;unfold D at this
    by_cases d:3*a-4≤z ∧ z<3*a
    · exact False.elim (u.gap _ d.1 d.2 p.1)
    omega
  by_cases t:i≤k a c
  · rw [eq _ b t]
    exact f.high s sw b v (fun e p=>h e p.1)
  have g:=(f.wide s (i:=c-2) (by omega) (by omega) (by omega) (by omega) v (by omega : c-2<i)).2
  apply done (survives (u.row (a+(c-2)) (by omega) (by omega)) (by omega) (by omega))
  have eq' : duo a c P (a+i) (a+(c-2))=duo a c Q (a+i) (a+(c-2)) := by
    funext z;apply propext
    have vv:=congrFun (eq (c-2) (by omega) (by omega)) z
    unfold duo cut;unfold cut at vv; have jj:=iff_of_eq vv
    exact ⟨fun p=>⟨⟨(jj.mp ⟨p.1.1,p.2⟩).1,p.1.2⟩,p.2⟩,fun p=>⟨⟨(jj.mpr ⟨p.1.1,p.2⟩).1,p.1.2⟩,p.2⟩⟩
  change Loss a c off (duo a c P (a+i) (a+(c-2)))
  rw [eq'];exact g.2


end
end NearPass.Index
