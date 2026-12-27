import NearLineMiddlePassStrip
import NearLineMiddleFringeBriefLast
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

variable {q : Nat}

theorem Strip.pick (s : Size a c) (f : Strip a c q l r P) :
    ∃ z, 3*a≤z ∧ P z := by
  apply Classical.byContradiction
  intro n
  have h := (f.stats s).2
  rw [pop0 (by intro v j k p;exact n ⟨_,j,p⟩)] at h
  omega

theorem Strip.paired (s : Size a c) (f : Strip a c q l r P) (t : 3*a≤x) (p : P x) :
    pair a c P (a+(c-2)) x := by
  have := s.width;have := s.offset
  have h := (f.strip _ t).mp p
  obtain ⟨Q,y,g,k,l,copy,e⟩ := f.swap s t p
  have j := (g.dPair s l k).2.2
  rw [e] at j
  have v := (copy _ (by omega)).mp (g.left (c-2) (Nat.le_refl _))
  have w : duo a c P (a+(c-2)) x=duo a c P x (a+(c-2)) := by
    funext z;apply propext;rw [duoEq,duoEq];exact and_congr_right (fun _=>and_comm)
  exact reverseB s (by omega) (by omega) (by omega) v p (by unfold D;omega)
    (by rw [w];exact j)

theorem Strip.pen (s : Size a c) (f : Strip a c q l r P) (j : i<c-2) (v : i%2=1) :
    Quiet a c P (2*a+i) := by
  have := s.width;have := s.offset
  have := f.left;have := f.mid;have := f.right;have := f.start
  have ke : k a c=a+1-c := rfl
  by_cases e : i=c-3
  · subst i
    apply refute (y:=2*a-1)
    have p : P (2*a-1) := by
      rw [show 2*a-1=a+(a-1) by omega];exact (f.row _ (by omega)).mpr (by omega)
    refine ⟨survives p (by omega) (by omega),briefLast s (q:=q)
      (P:=duo a c P (2*a+(c-3)) (2*a-1)) (duoFrame f.toFrame (by omega) (by omega))
      f.start (by omega) f.odd ?_ ?_⟩
    · intro z j;rw [duoBefore (by omega) (by omega),f.row _ j];omega
    intro z l
    by_cases h : z<3*a
    · rw [duoEq,f.cols _ l h];unfold D;omega
    apply iff_of_false _ (by omega)
    intro p;have := (f.strip _ (by omega)).mp p.1.1;have := p.2;unfold D at this;omega
  have p : P (2*a-2) := by
    rw [show 2*a-2=a+(a-2) by omega];exact (f.row _ (by omega)).mpr (by omega)
  apply refute (y:=2*a-2)
  refine ⟨survives p (by omega) (by omega),
    (Index.pen s).corner (P:=duo a c P (2*a+i) (2*a-2)) (q:=q) (l:=i) ⟨duoFrame f.toFrame
      (by omega) (by omega),by omega,by omega,v,f.start,by omega,f.odd,?_,?_⟩⟩
  · intro t r
    rw [duoBefore (by omega) (by omega),f.row _ r];omega
  intro z l
  by_cases y : z<3*a
  · rw [duoEq,f.cols _ l y];unfold D;omega
  apply iff_of_false _ (by omega)
  intro p;have := (f.strip _ (by omega)).mp p.1.1;have := p.2;unfold D at this;omega

theorem Strip.even (s : Size a c) (f : Strip a c q l r P) (j : i≤c-2) (v : i%2=0) :
    Quiet a c P (2*a+i) := by
  have := s.width;have := s.offset
  obtain ⟨x,d,h⟩ := f.pick s
  obtain ⟨Q,y,g,_,_,copy,_⟩ := f.swap s d h
  have e : goodAt a c off (cut a c Q (2*a+i)) (a+2*(c-1)) := by
    by_cases l : i=c-2
    · subst i;exact g.midEnd s
    exact g.midEven s (by omega) v
  have w : duo a c P (2*a+i) (a+2*(c-1))=duo a c Q (2*a+i) (a+2*(c-1)) := by
    funext z;apply propext;rw [duoEq,duoEq]
    by_cases l : z<3*a
    · rw [copy _ l]
    exact iff_of_false (fun p=>by have := (f.strip _ (by omega)).mp p.1;have := p.2;unfold D at this;omega)
      (fun p=>by have := g.roof _ (by omega) p.1;have := p.2;unfold D at this;omega)
  exact refute (y:=a+2*(c-1)) ⟨⟨(copy _ (by omega)).mp e.1.1,e.1.2⟩,
    by change Loss a c off (duo a c P _ _);rw [w];exact e.2⟩

end
end NearPass.Index
