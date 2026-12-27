import NearLineMiddleCanopyOneSwing
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Pen

theorem Point.tail (s : Size a c) (f : Point a c P) :
    Loss a c off (duo a c P (2*a-1) a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have p := (f.row a (by omega) (by omega)).mpr (by omega)
  have n : above a (duo a c P (2*a-1) a)+2=above a P :=
    duoCount (f.last s) p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s
  have g := duoFrame (x:=2*a-1) (y:=a) f.toFrame (by omega) (by omega)
  refine ((common s).hall.pure g ?_).mpr ⟨by omega,Hall.classify s (lowLaw s) (Table.highRule s) g ?_ ?_⟩
  · intro i q; by_cases j : i<2*a
    · exact j
    have e := (f.col _ (by omega)).mp q.1.1; have := q.2; unfold D at this; omega
  · rintro i j ⟨u,r,⟨_,b0,b',_,o⟩|⟨v,_⟩⟩
    · have e : U a (duo a c P (2*a-1) a) i+1=U a P i :=
        popDrop (by omega) (by omega) p (fun z l r => by
          rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
      rw [f.early s (by omega)] at e
      unfold H at r
      by_cases h : a+k a c+i≤2*a-3
      · rw [Gap.add _ (j:=2*a-3) h (by omega),popfull (r:=2*a-3) (by
          intro z l v; exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
            ((f.row _ (by omega) (by omega)).mpr (by omega))),
          pop0 (l:=2*a-3) (by
            intro z b u p; have := (f.row _ (by omega) u).mp p.1.1
            have := p.1.2; unfold D at this; omega)] at r
        omega
      rw [pop0 (by intro z b u p; have := (f.row _ (by omega) u).mp p.1.1; have := p.1.2; unfold D at this; omega)] at r
      omega
    exact v.2 (by unfold D; omega)
  intro i j o
  have e : c-1<NearPass.d a c-1 := by unfold NearPass.d; omega
  exact o.middle (c-1) (by omega) e ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    ((f.row _ (by omega) (by omega)).mpr (by omega)))


theorem Point.loss (s : Size a c) (f : Point a c P) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have b0 := (f.row (a) (by omega) (by omega)).mpr (by omega)
  have b1 := (f.row (a+1) (by omega) (by omega)).mpr (by omega)
  have c0 := (f.col (2*a) (by omega)).mpr (by omega)
  have roof : ∀ z, P z → z<2*a+k a c := by
    intro z p; by_cases e : z<2*a
    · omega
    have n := (f.col _ (by omega)).mp p; omega
  apply recursion.mpr; refine ⟨id,?_⟩
  rintro ⟨i,p,v⟩
  by_cases l' : i<a
  · exact f.aQuiet s i l' ⟨p,v⟩
  by_cases u : 2*a≤i
  · exact meetC s (common s).hall f.toFrame roof (f.eb s) (f.ec s) b0 c0 u p v
  by_cases last : i=2*a-1
  · subst i
    exact done (survives b0 (by omega) (by omega)) (f.tail s) v
  by_cases z : i=a
  · subst i
    have n : above a (cut a c P a)+1=above a P := dPop (by omega) (by omega) (by omega) p
    have := f.eb s
    exact oddPure s (lowLaw s) (Table.highRule s) (f.toFrame.keep (by omega)) (by omega)
      (fun z p => by have := roof z p.1; have := p.2; unfold D at this; omega) v
  by_cases g : i=a+1 ∨ i=a+2
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
    have h : T a P i=1 := popSingle (by omega) (by omega) c0 (by
      intro z j u p; have := (f.col _ j).mp p; omega)
    have hs : H a c P (c-2)=1 := popSingle (by omega) (by omega) (f.last s) (by intros;omega)
    exact LowC.hitLow s (lowLaw s) f.toFrame (by rw [f.early s (by omega)]; omega)
      (by omega) hs (f.last s) (by omega) p b1 c0 (.inr (by omega)) v
  exact f.short s (by omega) (by omega) p v

#print axioms Point.loss

end
end NearPass.Index.Single
