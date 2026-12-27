import NearLineMiddleProtectedHingePen
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor.Pen LowC

theorem Dusk.pair (s : Size a c) (hh : HallLaw a c) (u : Dusk a c l t P)
    (h : 2*a≤x) (p : P x) : ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have := u.start;have := u.low
  have := u.aboveC s h p
  refine nearPair s hh u.toFrame ?_ u.even (u.size s) h (by unfold k at *;omega) p
    ((u.right _ (by omega)).mpr (by omega))
  intro i v;left;by_cases l : i<2*a
  · omega
  exact u.aboveC s (by omega) v

theorem Prev.good (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Prev a c l t P) : Loss a c off P := by
  have := s.width;have := s.offset;have := s.even;have := u.lt;have := u.low;have := u.odd
  have := u.start;have := u.top;have := u.parity
  have ke : k a c=a+1-c := rfl
  have hh:=hallLaw s ll hl
  have last := (u.full (2*a-1) (by omega) (by omega)).mpr (by omega)
  have z : H a c P (c-3)=1 :=
    popSingle (x:=2*a-1) (by omega) (by omega) last
      (by intro z h v p;have := (u.full z (by omega) v).mp p;omega)
  have free : AFree a c P := by
    refine aQuiet s ll hl u.toFrame (u.row 0 (by omega)) ?_
    intro i h v p
    have lb : c-3≤i := by
      by_cases q : c-3≤i
      · exact q
      have := oneAt ((u.full (2*a-3) (by omega) (by omega)).mpr (by omega))
        (by omega) (by omega) (by omega) (by omega) v p
      omega
    by_cases g : i=c-2
    · left;unfold U;rw [popfull (by intro z h v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h;exact u.row _ (by omega))];omega
    have w := lineCount (i:=i) s (by omega) (by omega) u.right
    right;split at w <;> omega
  apply recursion.mpr
  refine ⟨id,?_⟩
  rintro ⟨x,p,L⟩
  by_cases e : x<a
  · exact free _ e ⟨p,L⟩
  by_cases h : 2*a≤x
  · exact u.pair s hh h p L
  by_cases y : x=2*a-1
  · subst x;exact done (survives ((u.right (2*a+(t-1)) (by omega)).mpr (by omega))
      (by omega) (by omega)) (Anchor.Pen.ret s ll hl (twoRowsLaw s ll hl) (originLaw s ll hl) (u.ret s)) L
  have ne : x≠2*a-2 := fun g=>(u.full _ (by omega) (by omega)).mp p g
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  by_cases v : i=0
  · subst i
    have n : above a (cut a c P (a+0))+1=above a P := dPop (by omega) (by omega) (by omega) p
    have q := (hh.pure (u.toFrame.keep (by omega)) (by
      intro z t;by_cases y : z<2*a
      · omega
      have := u.aboveC s (by omega) t.1;have := t.2;unfold D at this;omega)).mp L
    have := u.even;have := q.1;omega
  by_cases h : i=1
  · subst i
    have cutU : U a P (c-2)%2=0 := by
      unfold U;rw [popfull (by intro z h v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h;exact u.row _ (by omega))];omega
    have f := lineCount (i:=1) s (by omega) (by omega) u.right
    exact hitLow s ll u.toFrame cutU (by omega) (Guarded.lastH s last) last (by omega) p p
      ((u.right _ (by omega)).mpr (by omega)) (by split at f <;> omega) L
  let j := if i=2 then 3 else 2
  have r : j=3 ∧ i=2 ∨ j=2 ∧ i≠2 := by unfold j;split <;> omega
  exact done (survives (u.row j (by omega)) (by omega) (by omega))
    (Anchor.anchor s ll hl hh (u.hits s p (by omega) (by omega))) L

#print axioms Prev.good
end
end NearPass.Hinge
