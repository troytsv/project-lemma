import NearLineMiddleAnchorExtPierce
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem Pierce.lastOne (s : Size a c) (f : Pierce a c h l z P) (w : l=1) :
    OddEnd a c (c-3) 2 (duo a c P (2*a-1) (2*a+2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  have n := f.h2 s w; have d := (f.low s).2.2
  have e : H a c (duo a c P (2*a-1) (2*a+2)) 2+1=H a c P 2 :=
    popDrop (by omega) (by omega) (f.last s) (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have e' : above a (duo a c P (2*a-1) (2*a+2))+1=above a P :=
    popDrop (by omega) (by omega) (f.last s) (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have same : ∀ i, i<2*a-1 → (duo a c P (2*a-1) (2*a+2) i ↔ P i) :=
    fun i l => duoSame (by omega) (by omega) (by omega) (by omega)
  have b1 := (same _ (by omega)).mpr (f.front 1 (by omega))
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,by omega,by omega,
    fun p => p.1.2 (.inl rfl),
    (same _ (by omega)).mpr (f.front 0 (by omega)),?_,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((f.row _ (by omega)).mpr ⟨by omega,by omega⟩),?_,by omega,
    f.shifted.sub (Nat.le_refl _) (by omega) rfl |>.byEq (by omega)
      (fun z l r => same _ (by omega)),?_,fun z p => by
        by_cases j : z<2*a
        · omega
        have := (f.row _ (by omega)).mp p.1.1; omega,
    .inr ⟨rfl,b1,fun p => by have := (f.row _ (by omega)).mp p.1.1; omega⟩⟩
  · exact (same _ (by omega)).mpr (f.edge s)
  · unfold U
    rw [popEq (Q:=P) (fun z l r => same _ (by omega)),popfull (by
      intro z l r; obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      exact f.front _ (by omega))]
    omega
  intro i j v o
  rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),
    f.row _ (by omega),f.row _ (by omega)]
  omega

theorem Pierce.lastMany (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Pierce a c h l z P) (w : 1<l) :
    Loss a c off (duo a c P (2*a-1) a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  have p : P a := f.front 0 (by omega)
  have n : above a (duo a c P (2*a-1) a)+2=above a P :=
    duoCount (f.last s) p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have db := (f.low s).2.2
  have g := duoFrame (x:=2*a-1) (y:=a) f.toFrame (by omega) (by omega)
  refine (hh.pure g ?_).mpr ⟨by omega,Hall.classify s ll hl g ?_ ?_⟩
  · intro i q; have := f.bound s i q.1.1; have := q.2; unfold D at this; omega
  · rintro i j ⟨u,r,⟨_,_,_,_,_⟩|⟨v,_⟩⟩
    · have n : H a c (duo a c P (2*a-1) a) i+1=H a c P i :=
        popDrop (by omega) (by omega) (f.last s) (fun z l r => by
          rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
      rw [f.suffix s w (by omega)] at n
      have e : U a (duo a c P (2*a-1) a) i+1=U a P i :=
        popDrop (by omega) (by omega) p (fun z l r => by
          rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
      have v : U a P i%2=1 :=
        oddFrom p (by omega) (f.shifted.sub (Nat.le_refl _) (by omega) rfl) (by omega)
      omega
    exact v.2 (by unfold D; omega)
  intro i j o
  obtain ⟨Q,g,v⟩ := f.beforeB
  exact o.blocksK ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    ((v _ (by omega) (by omega)).mpr ⟨g.high s (by omega) (by omega),by omega⟩))

end
end NearPass.Anchor.Spine
