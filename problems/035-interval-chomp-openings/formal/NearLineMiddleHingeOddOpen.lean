import NearLineMiddleHingeOddSolve
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem firstGap (s : Size a c) (h : Split a c r P) (gap : ∃ i,i<c-2 ∧ ¬P (a+i)) :
    ∃ u, r<u ∧ u<c-2 ∧ u%2=0 ∧ ¬P (a+(u+1)) ∧ ∀ i,i≤u → (P (a+i) ↔ i≠u) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  obtain ⟨i,l,d⟩:=gap
  let G : Board:=fun j => ¬P (a+j)
  have q : pop G 0 (c-2)≠0 :=fun e => popVoid e (Nat.zero_le i) l d
  obtain ⟨u,_,b,p,f⟩:=popMin q
  change ¬P (a+u) at p
  have j : r<u := Nat.lt_of_not_ge fun t =>p (h.row _ t)
  have hi (i) (b : i<u) : P (a+i) := Classical.byContradiction (f _ (by omega) b)
  have ev : u%2=0 := by
    by_cases v : u%2=0
    · exact v
    have g:=h.bp (a+(u-1)) (by omega) (by omega) (by omega)
    rw [show a+(u-1)+1=a+u by omega] at g
    exact (p (g.mp (hi _ (by omega)))).elim
  refine ⟨u,j,b,ev,?_,?_⟩
  · rw [←Nat.add_assoc,←h.bp _ (by omega) (by omega) (by omega)]
    exact p
  intro i l
  exact ⟨fun q w => p (w ▸ q),fun v => hi _ (by omega)⟩

theorem rowOdd (s : Size a c) (h : Split a c r P) : above a P%2=1 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  have n:=h.bp.even (by omega)
  have g:=h.center
  unfold above
  rw [Gap.add _ (j:=a+(r+1)) (by omega) (by omega),
    Gap.add _ (l:=a+(r+1)) (j:=a+(c-2)) (by omega) (by omega),
    Gap.add _ (l:=a+(c-2)) (j:=a+2*(c-1)) (by omega) (by omega),
    popfull h.high,popfull (l:=a) (r:=a+(r+1)) (by
      intro z b h'
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
      exact h.row _ (by omega))]
  omega

theorem enter (s : Size a c) (h : Split a c r P) (l : 2≤t) (v : t<r) (e : t%2=0)
    (d : Anchor.far a c (cut a c P (a+t))%2=0)
    (p : P (3*a-2)) (gap : ∃ i,i<c-2 ∧ ¬P (a+i)) :
    ∃ u,Rack a c t u (duo a c P (a+t) (2*a-1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  obtain ⟨u,b,z,o,m,f⟩:=firstGap s h gap
  have last : P (3*a-1) := by
    rcases h.style with g|g|g
    · exact (g _ (by omega) (by omega) p).elim
    · exact g.last.mp p
    have := (g.edge p).1;omega
  let Q:=duo a c P (a+t) (2*a-1)
  have r' : P (2*a-1) :=h.high _ (by omega) (by omega)
  have eb : above a Q + 2=above a P :=
    duoCount (h.row _ (by omega : t≤r)) r' (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) c
  have g (i) (b : i<t) : Q (2*a+i) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.cols _ (by omega))
  have front (i) (b : i≤u) : Q (a+i) ↔ i≠t ∧ i≠u := by
    unfold Q;rw [duoBefore (by omega) (by omega),f i b];omega
  have ro (z) (p : Q z) : z<3*a := by
    have := h.bound _ p.1.1;have :=p.2;unfold D at this;omega
  have far : F a c Q+1=Anchor.far a c (cut a c P (a+t)) := by
    have q : cut a c P (a+t) (3*a-1) := ⟨last,by unfold D;omega⟩
    apply popDrop (by omega) (by omega) q
    intro i b t;unfold Q duo cut;apply and_congr_right;intro;unfold D;omega
  refine ⟨u,⟨duoFrame h.toFrame (by omega) (by omega),l,e,by omega,z,o,ro,
    show above a Q%2=1 by have :=rowOdd s h;omega,front,?_,g 0 (by omega),g _ (by omega),?_,?_,?_,
    show F a c Q%2=1 by omega⟩⟩
  · intro i b j;rw [duoBefore (by omega) (by omega),and_iff_right (h.high _ (by omega) (by omega))];omega
  · intro i j y _
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    exact iff_of_true (g i (by omega)) (by rw [Nat.add_assoc];exact g _ (by omega))
  · intro i d;have := d.1;have :=d.2.1.2;unfold D at this;omega
  intro i q
  have :=q.1
  by_cases e : u<i
  · exact e
  exact (m (Hall.forced s h.toFrame q.2.1.1 (by omega) (by omega) (by omega) (by omega))).elim

#print axioms enter

end
end NearPass.Hinge.OddFar
