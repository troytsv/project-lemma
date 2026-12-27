import NearLineMiddleFringeTurnB
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Pen

theorem Turn.tail (s : Size a c) (f : Turn a c l P) :
    Loss a c off (duo a c P (2*a-1) a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.lo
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


theorem Turn.loss (s : Size a c) (f : Turn a c l P) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.lo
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
  by_cases g : i=a+1
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
    have h : T a P i=1 := popSingle (by omega) (by omega) c0 (by
      intro z j u p; have := (f.col _ j).mp p; omega)
    have hs : H a c P (c-2)=1 := popSingle (by omega) (by omega) (f.last s) (by intros;omega)
    exact LowC.hitLow s (lowLaw s) f.toFrame (by rw [f.early s (by omega)]; omega)
      (by omega) hs (f.last s) (by omega) p b1 c0 (.inr (by omega)) v
  exact f.move s (by omega) (by omega) p v

#print axioms Turn.loss

open Single

theorem turn (s : Size a c) (f : Slide a c l P) (lo : 3≤l) (hi : l≤c-7) :
    Turn a c l (duo a c P (2*a-3) (a+c)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  refine ⟨duoFrame f.toFrame (by omega) (by omega),lo,by omega,?_,?_⟩
  · intro z b r;rw [duoBefore (by omega) (by omega),f.row b r];omega
  intro z b
  rw [duoEq];unfold D
  have g : z<2*a+c → (P z ↔ z≠2*a+l ∧ z≠2*a+(c-2)) := by
    intro r
    by_cases h : z<2*a+(c-3)
    · rw [f.atC b h];omega
    rcases show z=2*a+(c-3) ∨ z=2*a+(c-2) ∨ z=2*a+(c-1) by omega with e|e|e
    · subst z;exact iff_of_true f.left (by omega)
    · subst z;exact iff_of_false f.miss (by omega)
    subst z;exact iff_of_true f.right (by omega)
  by_cases h : z<2*a+c
  · rw [g h];omega
  exact iff_of_false (by rintro ⟨p,t⟩;have :=f.bound _ p;omega) (by omega)

theorem upB (s : Size a c) (f : Slide a c l P) (lo : 3≤l) (hi : l≤c-7)
    (b : a≤z) (r : z<2*a) (p : P z) : won a c (cut a c P z) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=(f.row b r).mp p
  by_cases v : z≤a+(c-3)
  · rw [f.erased s b v]
    exact fun g=>(recursion.mp (Pen.quiet s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s) (Table.double s) (Table.origin s) (f.trim s))).2
      ⟨z,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p,g⟩
  by_cases u : z=2*a-1
  · subst z
    exact f.finalB s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s)
  by_cases t : z=2*a-3
  · subst z;exact done (survives (f.get (z:=a+c) (by omega) (by omega) (by omega))
      (by omega) (by omega)) ((turn s f lo hi).loss s)
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le b
  apply done (survives (f.get (z:=a+(c-5)) (by omega) (by omega) (by omega)) (by omega) (by omega))
  change Loss a c off (duo a c P (a+y) (a+(c-5)))
  have := f.odd
  apply Pen.small s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s) (Table.double s) (Table.origin s)
    (l:=l) (m:=c-5) (y:=y)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,?_,?_⟩
  · intro i b d;rw [duoBefore (by omega) (by omega),f.row b d];omega
  intro i b;rw [duoEq];unfold D
  by_cases h:i<2*a+(c-5)
  · rw [f.atC b (by omega)];omega
  exact iff_of_false (by rintro ⟨p,t⟩;have :=f.bound _ p;omega) (by omega)

#print axioms upB

end
end NearPass.Index
