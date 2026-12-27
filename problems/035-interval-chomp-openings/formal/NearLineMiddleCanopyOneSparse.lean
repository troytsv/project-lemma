import NearLineMiddleCanopyOneOdd
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Sparse.first (s : Size a c) (h : Sparse a c t P) (q : P x)
    (l : 2*a+k a c≤x) : pair a c P a x := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  have :=h.roof _ q
  let Q:=duo a c P a x
  have eb : above a Q+1=above a P := by
    apply popDrop (by omega) (by omega) (h.zero s)
    intro z b d;unfold Q;rw [duoBefore (by omega) (by omega)];apply and_congr_right;intro;omega
  have f : F a c Q+1=F a c P := by
    apply popDrop l (by omega) q
    intro z b d;unfold Q;rw [duoEq];apply and_congr_right;intro;unfold D;omega
  have :=h.eb s;have :=h.par
  have m : MinB a Q 2 := by
    refine ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((h.row _ (by omega) (by omega)).mpr (by omega)),?_⟩
    intro i b p;have :=(h.row _ (by omega) (by omega)).mp p.1.1
    have :=p.1.2;unfold D at this;omega
  have v : Loss a c off Q := by
    apply (Table.origin s).far (P:=Q) (duoFrame h.toFrame (by omega) (by omega))
      (fun _ p =>by have :=h.roof _ p.1.1;omega) _ (by omega) (by omega) m rfl
    intro z p b;have :=p.1.2;unfold D at this
    exact h.gap _ p.1.1 (by omega)
  have eq : duo a c P x a=Q := by
    funext z;apply propext;unfold Q;rw [duoEq,duoEq];exact and_congr_right (fun _=>and_comm)
  exact ⟨⟨⟨q,by unfold D;omega⟩,v⟩,survives (h.zero s) (by omega) (by omega),by change Loss a c off (duo a c P x a);rw [eq];exact v⟩

theorem Sparse.lowMove (s : Size a c) (h : Sparse a c t P)
    (p : P x) (l : a<x) (d : x<a+(c-2)) :
    goodAt a c off (cut a c P x) (c-2) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  let Q:=cut a c P x
  have n : U a Q (c-2)+1=U a P (c-2) := dPop (by omega) (by omega) (by omega) p
  have g : H a c Q (c-2)=1 := by
    have y : H a c Q (c-2)=H a c P (c-2) := cPop (by omega) (by omega)
    rw [y,h.tail s (by omega)];omega
  have o : Q (2*a) := survives h.origin (by omega) (by omega)
  have z : T a Q (c-2)=1 := by
    apply popSingle (by omega) (by omega) o
    intro z b d q;by_cases e : 2*a<z
    · have :=h.gap z q.1 e;omega
    omega
  have :=h.count s
  apply (lowLaw s Q (h.toFrame.keep (by omega)) _ (by omega)).mpr
  exact ⟨by omega,by rw [g],.inr ⟨o,by rw [z],g,
    survives ((h.row _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega)⟩⟩

theorem Sparse.rest (s : Size a c) (h : Sparse a c t P)
    (p : P x) (l : a+(c-2)≤x) (d : x<2*a) : won a c (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  let Q:=cut a c P x
  have b : above a Q+1=above a P := dPop (by omega) (by omega) d p
  have :=h.eb s
  have z : Q a := survives (h.zero s) (by omega) (by omega)
  have o : Q (2*a) := survives h.origin (by omega) (by omega)
  have f : Frame a c Q :=h.toFrame.keep (by omega)
  by_cases e : x=2*a-1
  · exact (Table.origin s).even (P:=Q) ⟨f,z,fun q =>q.2 (.inl e),o,
      fun _ q =>by have :=h.roof _ q.1;omega,fun i q g =>h.gap i q.1 g⟩ (by omega)
  by_cases odd : F a c Q%2=1
  · have last : Q (2*a-1) :=
      survives ((h.row _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega)
    let R:=cut a c Q (2*a-1)
    have y : above a R+1=above a Q:=dPop (by omega) (by omega) (by omega) last
    have u : F a c R=F a c Q := by
      apply popEq;intro z b d;unfold R cut;apply and_iff_left_of_imp
      intro q;have :=h.roof _ q.1;unfold D;omega
    apply done last
    apply (Table.origin s).odd (b:=2) (P:=R)
      ⟨f.keep (by omega),survives z (by omega) (by omega),fun q =>q.2 (.inl rfl),
        survives o (by omega) (by omega),fun _ q =>by have :=h.roof _ q.1.1;omega,
        fun i q g =>h.gap i q.1.1 g⟩ (by omega) (by rw [u];exact odd) _ rfl
    refine ⟨survives (survives (survives ((h.row _ (by omega) (by omega)).mpr (by omega))
      (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega),?_⟩
    intro i j q;have :=(h.row _ (by omega) (by omega)).mp q.1.1.1
    have :=q.2;unfold D at this;omega
  let R:=cut a c Q (2*a)
  have y : above a R=above a Q := cPop (by omega) (by omega)
  have u : F a c R=F a c Q := cPop (by omega) (by omega)
  have v (i) (p : Left a c R i) : False := by
    have :=p.2.2;unfold D at this
    have :=p.1;have :=h.gap _ p.2.1.1 (by omega);omega
  have m : Hall.L a c R=0 := by
    apply pop0;intro z b d q
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b;exact v i ⟨by omega,q⟩
  apply done o
  exact (Table.double s (P:=R) ⟨f.keep (by omega),fun _ q=>by have :=h.roof _ q.1.1;omega,
    survives z (by omega) (by omega),fun q =>q.2 (.inl rfl)⟩).mpr
    (.inl ⟨by omega,by rw [counts s];omega,fun _ g _ => (v _ g.mem).elim⟩)

#print axioms Sparse.rest

end
end NearPass.Index.Single
