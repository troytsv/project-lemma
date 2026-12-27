import NearLineMiddleAnchorReserveBriefB
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Run.extend (v : Run P i j) (b : j≤r) (n : ∀ z,j≤z → z<r → ¬P z) : Run P i r := by
  obtain ⟨m,t⟩:=v
  refine ⟨m,?_⟩
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases g : r=j
    · subst r;exact t
    obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
    exact .skip (ih _ (by omega) (by omega) (fun _ d u=>n _ d (by omega))) (n _ (by omega) (by omega))

theorem Brief.swap (s : Size a c) (f : Brief a c P)
    (t : u≤c-4) (p : P (3*a+u)) (run : Run P (3*a) (3*a+u)) (n : ∀ z,3*a+u<z → ¬P z) :
    pair a c P (a+(c-2)) (3*a+u) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P (a+(c-2)) (3*a+u)
  have b (z) (l:a≤z) (r:z<2*a) : Q z ↔ z≠a+(c-1) ∧ z≠a+(c-2) :=by
    unfold Q;rw [duoBefore (by omega) (by omega),f.row _ l r];omega
  have right (z) (l:2*a≤z) (r:z<3*a) : Q z ↔ z<2*a+(c-3) :=by
    unfold Q;rw [duoEq,f.left _ l r];unfold D;omega
  have tail : ∀ z,3*a+u≤z → ¬Q z := by
    intro z l h
    have w:=h.2;unfold D at w;exact n _ (by omega) h.1.1
  have front : ∀ z,a≤z → z<a+(c-2) → Q z := fun _ _ _=>(b _ (by omega) (by omega)).mpr (by omega)
  have pl : Panel a c (c-3) Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,
      .inr ⟨c-2,c-1,by omega,by omega,by omega,?_⟩,
      fun _ _=>front _ (by omega) (by omega),by intro d;omega,?_,right,
      fun z p=>by apply Classical.byContradiction;intro _;exact tail _ (by omega) p⟩
    · intro z l r;rw [b _ (by omega) (by omega)];omega
    intro z l h
    have d : z=c-3 := h.elim id (fun n=>False.elim (n (front _ (by omega) (by omega))))
    unfold U;rw [popfull (fun _ _ _=>front _ (by omega) (by omega))];omega
  have g : Loss a c off Q := by
    apply fall s (r:=c-3) (u:=c-3)
    refine ⟨pl,.inl rfl,fun z l=>tail _ (by omega),?_,?_⟩
    · obtain ⟨m,k⟩:=run
      exact Run.extend ⟨m,k.byEq (fun _ _ _=>by unfold Q;rw [duoEq];exact and_iff_left (by unfold D;omega))⟩
        (by omega) (fun _ d _=>tail _ d)
    rintro w ⟨l,p,n⟩
    have h : w≤c-3 := Nat.le_of_not_gt (fun v=>n _ (Nat.le_refl _) v (pl.high.edge s))
    omega
  have d := (f.row (a+(c-2)) (by omega) (by omega)).mpr (by omega)
  exact ⟨⟨⟨p,by unfold D;omega⟩,g⟩,survives d (by omega) (by omega),by unfold Q at g;rw [swapped] at g;exact g⟩
end
end NearPass.Anchor.Reserve
