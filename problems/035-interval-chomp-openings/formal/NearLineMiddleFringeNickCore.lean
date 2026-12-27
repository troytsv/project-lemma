import NearLineMiddleFringeNickStopBase
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem nickFirst (s : Size a c) (f : Frame a c P)
    (b : ∀ z,a≤z → z<a+2 → P z)
    (hi : ∀ z,a+k a c+2≤z → z<2*a → P z) : won a c (cut a c P a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  refine nickB0 s f (i:=2) (by omega) (b _ (by omega) (by omega)) (b _ (by omega) (by omega))
    ?_ ?_ (by omega)
  · unfold H;rw [popfull hi];omega
  unfold U;rw [popfull b];omega

theorem nickCore (s : Size a c) (f : Frame a c P) (n : U a P (c-2)%2=0) (e : above a P%2=0)
    (gap : ¬P (a+2)) (hi : ∀ z,a+k a c+2≤z → z<2*a → P z)
    (row : ∀ z,2*a≤z → (P z ↔ z<2*a+2)) : Loss a c off P :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have last :=hi (2*a-1) (by omega) (by omega)
  refine anchor s (lowLaw s) (Table.highRule s) (common s).hall (x:=2) (r:=2) (t:=c-2)
    ⟨⟨f,by omega,by omega,rfl,by omega,rfl,e,gap,?_,row⟩,by omega,by omega,by omega,last,n,
      Guarded.lastH s last,?_⟩
  · intro z b d o
    have t : ∀ w,a≤w → w<a+2 → P w := by
      intro w v r
      exact f.field.2.2 _ ((row (w+a) (by omega)).mpr (by omega)) w (.inr (by omega)) (by unfold D;omega)
    exact iff_of_true (t _ b d) (t _ (by omega) (by omega))
  unfold H;rw [popfull hi];omega

structure Stop (a c : Nat) (P : Board) : Prop extends Frame a c P where
  pre : ∀ z,a≤z → z<a+2 → P z
  three : P (a+3)
  gap : ¬P (a+2)
  blank : ¬P (a+(c-3))
  hi : ∀ z,a+k a c+2≤z → z<2*a → P z
  row : ∀ z,2*a≤z → (P z ↔ z<2*a+2 ∨ z=3*a+1)
  n : U a P (c-2)%2=1
  odd : above a P%2=1

theorem Stop.twin (s : Size a c) (u : Stop a c P) (v:3≤i) (t:i<c-2) (q:P (a+i)) :
    pair a c P (a+i) (3*a+1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have tip:=(u.row (3*a+1) (by omega)).mpr (by omega)
  have n : U a (duo a c P (a+i) (3*a+1)) (c-2)+1=U a P (c-2):=by
    unfold duo U;rw [cPop (by omega) (by omega)]
    exact dPop (by omega) (by omega) (by omega) q
  have e : above a (duo a c P (a+i) (3*a+1))+1=above a P:=by
    unfold duo above;rw [cPop (by omega) (by omega)]
    exact dPop (by omega) (by omega) (by omega) q
  have :=u.n;have :=u.odd
  have l : Loss a c off (duo a c P (a+i) (3*a+1)) :=by
    refine nickCore s (duoFrame u.toFrame (by omega) (by omega)) (by omega) (by omega)
      (fun p=>u.gap p.1.1) (fun z b d=>(duoSame (by omega) (by omega) (by omega)
        (by omega)).mpr (u.hi _ b d)) ?_
    intro z b;rw [duoEq,u.row _ b];unfold D;omega
  exact ⟨⟨⟨tip,by unfold D;omega⟩,l⟩,⟨survives q (by omega) (by omega),by rw [←swapped] at l;exact l⟩⟩

theorem Stop.upper (s : Size a c) (u : Stop a c P) (v:c-2≤i) (t:i<a) (q:P (a+i)) :
    pair a c P (a+1) (a+i) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have h:=u.pre (a+1) (by omega) (by omega)
  have n : U a (duo a c P (a+1) (a+i)) (c-2)+1=U a P (c-2):=by
    unfold duo U;rw [cPop (by omega) (by omega)]
    exact dPop (by omega) (by omega) (by omega) h
  have e : above a (duo a c P (a+1) (a+i))+2=above a P:=
    duoCount h q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have :=u.n;have :=u.odd
  refine both h q (by omega) (by omega) (by omega)
    (singleZero s (duoFrame u.toFrame (by omega) (by omega)) ?_
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.pre _ (by omega) (by omega)))
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.three)
    (fun p=>p.1.2 (.inl rfl)) (fun p=>u.gap p.1.1) ?_ ?_ (by omega) (fun p=>u.blank p.1.1)
    (by omega))
  · intro z b;rw [duoEq,u.row _ b];unfold D;omega
  · by_cases t:2*a-1=a+i
    · exact .inr ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.hi _ (by omega) (by omega)))
    exact .inl ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.hi _ (by omega) (by omega)))
  by_cases t:2*a-2=a+i
  · exact .inr ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.hi _ (by omega) (by omega)))
  exact .inl ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.hi _ (by omega) (by omega)))

end
end NearPass.Index
