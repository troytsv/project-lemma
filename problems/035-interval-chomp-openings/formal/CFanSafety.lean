import CFanUpdate
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

variable {s : FState}

theorem Reads.moreE (u : Reads a p i P s) (v : Legal a p P)
    (q : s.seenE=true ∨ P (2*a+i)) : ∃ j, j<i+4 ∧ P (2*a-3+j) := by
  have := v.wide
  exact extRight (Q:=fun j=>P (2*a-3+j)) u.seen (by rwa [show 2*a-3+(i+3)=2*a+i by omega])

theorem Reads.moreW (u : Reads a p i P s) (v : Legal a p P)
    (q : s.gapW=true ∨ ¬P (a+i)) : ∃ j, j<i+4 ∧ ¬P (a-3+j) := by
  have := v.wide
  exact extRight (Q:=fun j=>¬P (a-3+j)) u.lost (by rwa [show a-3+(i+3)=a+i by omega])

theorem Reads.moreR (u : Reads a p i P s)
    (q : s.gapR=true ∨ ¬P (p+4+i)) : ∃ j, j<i+4 ∧ ¬P (p+1+j) := by
  exact extRight (Q:=fun j=>¬P (p+1+j)) u.miss (by rwa [show p+1+(i+3)=p+4+i by omega])

theorem Reads.safe (u : Reads a p i P s) (v : Legal a p P) (b : i<p) :
    (s.next (entry a p i P) (decide (i%2=1))).hit=true ↔
      s.hit=true ∨ witness a (i+1) P := by
  have := v.wide; have := v.low
  change (_ || _ || _ || _ || _ || _ || _) = true ↔ _
  simp only [entry]
  rw [Bool.or_eq_true, u.alarm]
  refine or_congr ?_ Iff.rfl
  classical
  rw [show (s.gapX || !present P i) = decide (∃ j, j<i+1 ∧ ¬P j) from
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,u.newGap])]
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',present_iff,absent_iff,
    decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro (((((ok|⟨w,j,t,r⟩)|⟨e,d⟩)|⟨z,f⟩)|⟨g,l⟩)|⟨h,f⟩)
    · exact ok
    · exact (r (v.closed j _ (by unfold ground; omega) w (by unfold D; omega))).elim
    · obtain ⟨j,t,r⟩ := u.moreW v d
      exact (r (v.closed _ _ (by unfold ground; omega) e (by unfold D; omega))).elim
    · obtain ⟨j,t,r⟩ := u.moreE v z
      exact (f (v.closed _ _ (by unfold ground; omega) r (by unfold D; omega))).elim
    · rcases l with l|l
      · obtain ⟨j,t,r⟩ := u.moreR l
        exact (r (v.closed _ _ (by unfold ground; omega) g (by unfold D; omega))).elim
      obtain ⟨j,t,r⟩ := v.gap _ b g
      have : i<j := by
        apply Classical.byContradiction; intro n
        exact l ⟨j,by omega,r⟩
      exact (r (v.closed _ _ (by unfold ground; omega) g (by unfold D; omega))).elim
    obtain ⟨j,t,r⟩ := u.someF h
    rcases f with f|f <;>
      exact (f (v.closed _ _ (by unfold ground; omega) r (by unfold D; omega))).elim
  intro g
  exact .inl (.inl (.inl (.inl (.inl g))))

theorem Reads.next (u : Reads a p i P s) (v : Legal a p P) (b : i<p) :
    Reads a p (i+1) P (s.next (entry a p i P) (decide (i%2=1))) := by
  constructor
  · simpa [FState.next,entry] using u.moreE v
  · simpa [FState.next,entry] using u.moreR
  · simp [FState.next,entry]
    exact extRight (Q:=fun j=>P (2*a-(p+3)+j)) u.someF
  · exact u.newGap
  · simpa [FState.next,entry] using u.moreW v
  · exact u.par
  · exact u.highStep
  · exact u.lowStep
  rw [u.safe v b,u.earlier]
  constructor
  · rintro (⟨t,l,r,w⟩|w)
    · exact ⟨t,l,by omega,w⟩
    exact ⟨i+1,by omega,by omega,w⟩
  rintro ⟨t,l,r,w⟩
  rcases Nat.eq_or_lt_of_le r with rfl|t'
  · exact .inr w
  exact .inl ⟨t,l,by omega,w⟩

theorem phaseReads (v : Legal a p P) (b : i≤p) : Reads a p i P (phase a p P i) := by
  induction i with
  | zero => exact beginRead v
  | succ i ih => exact (ih (by omega)).next v b

end
end Current.Fan
