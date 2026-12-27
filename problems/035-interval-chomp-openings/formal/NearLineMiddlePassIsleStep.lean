import NearLineMiddlePassIsleZero
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1800000

open Anchor.Reserve
variable {u v w q d : Nat}


theorem IsleSix.lower (s : Size a c) (dry : IsleDryLaw a c) (f : IsleSix a c i P) (n : ¬Bad a c P)
    (odd : weight a c P%2=1) (island : Island a c P) (h : P (3*a) → P (3*a+1)) :
    pair a c P (3*a-2) (3*a-1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (3*a-2) (3*a-1)
  have eq (z) (j:3*a≤z) (t:z<3*a+(c-2)) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  have q : Flex a c i Q := (f.lift s (by omega) (.inl (by omega))).lift s (by omega) (.inl (by omega))
  apply both f.y f.x (by omega) (by omega) (by omega)
  refine dry q f.short (fun p=>f.blank p.1.1) (fun p=>p.1.2 (.inl rfl))
    (fun p=>p.2 (.inl rfl)) (badTransfer n (fun _ _ _=>eq _ (by omega) (by omega))) ?_
    (keepIsland s island eq) (fun p=>(eq _ (by omega) (by omega)).mpr (h p.1.1))
  unfold weight;rw [popEq eq];exact odd

theorem isleStep (s : Size a c) (dry : IsleDryLaw a c) : IsleStepLaw a c := by
  intro P i x f n odd island h low outer
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=f.short
  by_cases l : x<2*a
  · exact f.noB s low (fun q=>False.elim (q f.x))
      (fun _ j k m=>flankLaw s f.toFlex n (by omega) (by omega) m)
      (lastAny s f.toCore f.roof (fun p=>False.elim (f.blank p))) l
  intro w
  by_cases r : x<3*a-3
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    have :=(f.fullC _ (by omega) r).mp w.1
    by_cases k:j<c-2
    · exact f.nearIsle s f.short f.blank (iff_of_true f.y f.x) n odd h k w
    obtain ⟨_,g⟩:=f.cReply s (by omega : c-2≤j) (by omega) (by omega)
    exact refute g.2 w
  by_cases b:x<3*a
  · have q:=f.lower s dry n odd island h
    rcases (show x=3*a-3 ∨ x=3*a-2 ∨ x=3*a-1 by omega) with rfl|rfl|rfl
    · exact f.blank w.1
    · exact refute q.1 w
    exact refute q.2 w
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  have : t≠c-2:=fun e=>f.pin (e ▸ w.1)
  have := f.noD s w.1 (by omega) (f.roof _ w.1)
  obtain ⟨_,m⟩:=f.dReply s (by omega : c-1≤t) (by omega) (by omega)
  exact refute m.2 w

#print axioms isleStep

end
end NearPass.Index
