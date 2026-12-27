import NearLineMiddlePassStripC
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

variable {q : Nat}

theorem Strip.win (s : Size a c) (f : Strip a c q l r P) (sl : StripEarly a c) :
    Loss a c off P := by
  have := s.width;have := s.offset;have := s.even
  have := f.left;have := f.mid;have := f.right
  have left : ∀ z, a≤z → z<a+(c-2) → P z := by
    intro z j h;obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le j
    exact (f.row _ (by omega)).mpr (by omega)
  have row : ∀ z, 2*a≤z → z<2*a+(c-1) → P z := fun _ l h=>(f.cols _ l (by omega)).mpr h
  have total : U a P (c-2)%2=0 := by unfold U;rw [popfull left];omega
  have top : P (2*a-1) := by
    rw [show 2*a-1=a+(a-1) by omega];exact (f.row _ (by omega)).mpr (by omega)
  apply recursion.mpr
  refine ⟨id,?_⟩
  rintro ⟨x,h⟩
  by_cases l : x<a
  · have p : P (2*a-2) := by
      rw [show 2*a-2=a+(a-2) by omega];exact (f.row _ (by omega)).mpr (by omega)
    exact Wing.safe s f.toFrame (left _ (by omega) (by omega)) p top total x l h
  by_cases t : 3*a≤x
  · exact refute (f.paired s t h.1).2 h
  by_cases w : 2*a≤x
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le w
    have j := (f.cols _ w (by omega)).mp h.1
    by_cases k : i%2=1
    · exact f.pen s (by omega) k h
    exact f.even s (by omega) (by omega) h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  by_cases j : i<c-2
  · by_cases g : i=0 ∨ i%2=1
    · apply refute (y:=c-2) _ h
      apply Wing.lowAttack s f.toFrame (row _ (by omega) (by omega)) top total j h.1
      rcases g with n|n
      · exact .inr ⟨n,1,by omega,by omega,left _ (by omega) (by omega),rfl,by intros;omega⟩
      left;unfold T;rw [popfull (fun _ j v=>row _ j (by omega))];omega
    exact sl f (by omega) j (by omega) h
  by_cases u : i=c-2
  · subst i;obtain ⟨x,t,p⟩:=f.pick s;exact refute (f.paired s t p).1 h
  exact refute (Wing.nearPair s f.toFrame (t:=c-1) (by omega) (by omega) (by
    intro z p
    by_cases k : 3*a≤z
    · exact .inr ⟨k,by have := (f.strip _ k).mp p;omega⟩
    by_cases v : z<2*a
    · omega
    exact .inl ((f.cols _ (by omega) (by omega)).mp p)) (by omega) (by omega) h.1
    (row _ (by omega) (by omega)) (left _ (by omega) (by omega)) (f.stats s).1
    (by unfold T;rw [popfull row];omega)).1 h

theorem Double.stripB (s : Size a c) (f : Double a c i l r P) (sp : ¬Special c l r)
    (sl : StripEarly a c) (j : c-1<t) (u : t<(c-2)+(c-1)) (e : t%2=0) :
    Quiet a c P (a+t) := by
  have := s.width;have := s.offset;have := s.even;have := f.sep;have := f.high
  let q := t-(c-1)
  have qv : q=t-(c-1) := rfl
  by_cases b : r<q
  · apply restoreLow ((fill s f.toCore f.roof).noFlag s j u e (fun p=>f.pin (p.resolve_right (by omega))))
    intro z j h p
    have := mt (f.mask _ (by omega) h).mpr p
    unfold D;omega
  by_cases y : l<q
  · apply f.skip s (by omega) u e f.pin
    have := cutCount (l:=3*a+q) (r:=3*a+(c-2)) (P:=P) (x:=3*a+r)
      (by omega) (by omega) (by intro z j h;rw [f.mask _ (by omega) h];omega)
    change pop P (3*a+q) (3*a+(c-2))%2=0
    omega
  apply refute (y:=a+(c-1))
  let Q := duo a c P (a+t) (a+(c-1))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),Strip.win s
    (P:=Q) (q:=q) (l:=l) (r:=r) ⟨duoFrame f.toFrame (by omega) (by omega),
      by omega,by omega,by omega,f.sep,f.high,sp,?_,?_,?_⟩ sl⟩
  · intro z j;unfold Q;rw [duoBefore (by omega) (by omega),
      and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · intro z j h;unfold Q;rw [duoEq];unfold D
    exact ⟨by rintro ⟨_,_⟩;omega,fun q=>⟨f.before s j (by omega),by omega⟩⟩
  intro z j;unfold Q;rw [duoEq];unfold D
  by_cases d : z<3*a+(c-2)
  · rw [f.mask _ j d];omega
  exact iff_of_false (fun p=>by
    have := p.2;exact f.pin ((show z=3*a+(c-2) by omega) ▸ p.1)) (by omega)

#print axioms Double.stripB

end
end NearPass.Index
