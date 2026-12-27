import NearLineMiddleAnchorReserveCourt
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Court.dPair (s : Size a c) (f : Court a c q P) (t : 3*a≤z) (p : P z) :
    pair a c P (a+(c-2)) z := by
  have := s.width;have := s.offset; have := s.even
  have u := f.roof _ t p
  let Q := duo a c P (a+(c-2)) z
  have b := f.left s _ (Nat.le_refl _)
  have range : ∀ i, 2*a≤i → (Q i ↔ (i<2*a+(c-2)) ∨ 3*a≤i ∧ i<3*a+(c-2) ∧ P i ∧ i≠z) := by
    intro i l
    unfold Q;rw [duoEq];unfold D
    by_cases v : i<3*a
    · rw [f.zone _ l v];omega
    by_cases w : P i
    · have := f.roof _ (by omega) w
      simp only [w,true_and];omega
    simp [w];omega
  have cnt : above a Q+1=above a P := by
    have k : above a Q=above a (cut a c P (a+(c-2))) := cPop (by omega) (by omega)
    rw [k];exact dPop (by omega) (by omega) (by omega) b
  have := (f.oddB s)
  apply reverseB s (by omega) (by omega) (by omega) b p (by unfold D;omega)
  have h := common s
  apply Mid.state s h.high h.hall (shellLaw s h.high) (j:=c-2) (P:=Q)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by unfold k;omega,?_,?_,?_,
    fun _ l r=>(range _ l).mpr (.inl r),by omega,?_,?_,?_⟩
  · intro i q
    by_cases l : i<2*a
    · omega
    have := (range i (by omega)).mp q
    omega
  · exact fun _ j v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.before s j v)
  · intro i j v;unfold k at j
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.right s _ j v)
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
      popfull (r:=2*a+(c-2)) (fun _ l r=>(range _ l).mpr (.inl r)),
      pop0 (l:=2*a+(c-2)) (by intro i j k h; have := (range _ (by omega)).mp h;omega)]
    omega
  · have v : pop Q (3*a) (3*a+(c-2))+1=pop P (3*a) (3*a+(c-2)) := by
      apply popDrop t u p
      intro i j k
      rw [range _ (by omega)];simp [j,k,show ¬i<2*a+(c-2) by omega]
    have := f.live;omega
  rw [pop0 (by intro i j k;omega)]

theorem Court.low (s : Size a c) (f : Court a c q P) (l : i<c-2) (j : i=0 ∨ i%2=1) :
    goodAt a c off (cut a c P (a+i)) (c-2) := by
  have := s.width;have := s.offset
  apply NearPass.Wing.lowAttack s f.toFrame (f.rowC s (by omega) (by omega)) (f.right s _ (by unfold k;omega)
    (by omega)) (f.total s) l (f.left s _ (by omega))
  rcases j with t|t
  · exact .inr ⟨t,1,by omega,by omega,f.left s _ (by omega),rfl,by intro j k l;omega⟩
  left;unfold T;rw [popfull (fun _ j v=>f.rowC s j (by omega))];omega

theorem Court.win (s : Size a c) (f : Court a c q P)
    (b : ∀ i, 0<i → i<c-2 → i%2=0 → ¬goodAt a c off P (a+i))
    (d : ∀ i, i<c-2 → i%2=1 → ¬goodAt a c off P (2*a+i)) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even
  apply recursion.mpr
  refine ⟨fun t=>t,?_⟩
  rintro ⟨x,h⟩
  by_cases l : x<a
  · exact NearPass.Wing.safe s f.toFrame (f.left s 0 (by omega)) (f.right s _ (by unfold k;omega) (by omega))
      (f.right s _ (by unfold k;omega) (by omega)) (f.total s) x l h
  by_cases t : 3*a≤x
  · exact refute (f.dPair s t h.1).2 h
  by_cases w : 2*a≤x
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le w
    have j := (f.zone _ w (by omega)).mp h.1
    by_cases v : i=c-2
    · subst i; exact refute (f.midEnd s) h
    by_cases k : i%2=1
    · exact d i (by omega) k h
    exact refute (f.midEven s (by omega) (by omega)) h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  by_cases j : i<c-2
  · by_cases g : i=0 ∨ i%2=1
    · exact refute (f.low s j g) h
    exact b _ (by omega) j (by omega) h
  by_cases u : i=c-2
  · subst i;obtain ⟨u,_,p,_⟩:=f.reserve;exact refute (f.dPair s (by omega) p).1 h
  exact refute (NearPass.Wing.nearPair s f.toFrame (t:=c-1) (by omega) (by omega) (by
    intro z p
    by_cases k : 3*a≤z
    · exact .inr ⟨k,by have := f.roof z k p;omega⟩
    by_cases v : z<2*a
    · omega
    exact .inl ((f.zone _ (by omega) (by omega)).mp p)) (by omega) (by omega) h.1
    (f.rowC s (by omega) (by omega)) (f.left s 0 (by omega)) (f.oddB s)
    (by unfold T;rw [popfull (fun _ j t=>f.rowC s j t)];omega)).1 h

end
end NearPass.Anchor.Reserve
