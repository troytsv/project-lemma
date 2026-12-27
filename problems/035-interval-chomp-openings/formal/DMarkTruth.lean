import DMarkSafety
namespace Current.Lens
open Interval Watch
noncomputable section
variable {i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

variable {t : Nat} {p : Table} {c : Script} {l : List Tile} {D : Order}

theorem Tracks.truth (v : Tracks t P p l c)
    (o : List.Pairwise (connected D) l) (d : down D l P) :
    ∃ V, Reads p V c t ∧ settled p P l t c V := by
  induction v with
  | stop e =>
    refine ⟨fun i=>i=1,⟨by decide,rfl,fun _ _ _ _ g=>sumLast e g,
      fun _ _ _ _ h=>viewLast e h⟩,?_⟩
    rintro _ ⟨i,u,rfl⟩ _
    simp only [closing,Bool.and_eq_true] at e
    have k := fromEach e.2 u
    rw [run,root,or_comm]
    apply Iff.trans beq_iff_eq.symm
    rw [beq_iff_eq.mp k,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  | @next p l r a u w k link y ih =>
    have down' : down D w P := by
      have h : ∀ x, active w x → active (u::w) x := by
        rintro x ⟨v,m,s,rfl⟩
        exact ⟨v,List.mem_cons.mpr (.inr m),s,rfl⟩
      exact fun x y i j=>d x y (h x i) (h y j)
    obtain ⟨V,R,S⟩ := ih (List.pairwise_cons.mp o).2 down'
    obtain ⟨f,_,cf,align,join,T⟩ := link.link
    refine ⟨_,advance cf align join R,?_⟩
    rintro _ ⟨i,g,rfl⟩ m
    obtain ⟨z,s,h⟩ := T i (Nat.zero_le _) g (feed P u) (m u (by simp))
    have e := reuse y R S h (afterAllowed o d m)
    simp only [State.after] at e
    rw [run,unfoldRoot,e,insert R s rfl]
    grind only

theorem entry (v : Tracks t P p l c) (start : mem p ⟨2,0,0,0,true,3,0⟩)
    (o : List.Pairwise (connected D) l) (d : down D l P) :
    accepts l 2 P ↔ root t c 0 true 3 := by
  obtain ⟨V,r,s⟩ := v.truth o d
  have h := s _ start (by
    intro j _
    cases e : feed P j <;> simp [Watch.fits])
  exact h.trans (or_iff_right r.1)

#print axioms entry
end
end Current.Lens

