import DLFill
namespace Current.Delta
open Interval Fan
noncomputable section
variable {a c p i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

theorem Narrow.whole (s : Narrow a p P) (full : ∀ z, zone p (upper a p) z → P z) :
    filled a p P=P := by
  have popAll : pop P p (upper a p)=upper a p-p := popfull fun z u v=>full z ⟨u,v⟩
  have h := s.even
  funext z
  by_cases v : zone p (upper a p) z
  · have b := full z v
    unfold zone at v
    simp [filled,popAll,h.1,b]
  unfold zone at v
  unfold top at h
  rw [filled,ite_eq_right (by omega),ite_eq_right (by omega)]

/-- An absent L point makes the entire L prefix through it independent of the remaining board. -/
theorem Narrow.isolated (s : Narrow a p P) (f : zone p (upper a p) j) (g : ¬P j)
    (r : zone p (j+1) i) (w : ¬zone p (j+1) z) (t : P z) : ¬D a (p+4) i z := by
  have b := s.inside _ t
  have := s.wide;have := s.lo
  intro m
  apply g
  refine s.closed _ _ (.inl f.2) t ?_
  unfold zone at r f w;unfold upper at f
  unfold strip upper at b
  unfold D at m ⊢; omega

theorem Narrow.fillLoss (s : Narrow a p P) :
    Loss a (p+4) (EvenCut.earlier a (p+4)) P ↔
    Loss a (p+4) (EvenCut.earlier a (p+4)) (filled a p P) := by
  by_cases m : ∃ j, zone p (upper a p) j ∧ ¬P j
  · have h := s.even
    obtain ⟨j,f,g,e⟩ := endGap (by unfold top at h;omega) m
    have t : p≤j := f.1;have jh : j+1≤upper a p := f.2
    have same : ∀ z, ¬zone p (j+1) z → (P z ↔ filled a p P z) := by
      intro z w
      unfold zone at w
      rw [filled,ite_eq_right (by omega)]
      split
      · exact iff_true_intro (e z (by omega) (by omega))
      exact Iff.rfl
    have tw : Twins a p p (j+1) P (filled a p P) := by
      refine ⟨Nat.le_refl _,by omega,same,?_,?_,?_⟩
      · have b := s.parity
        rw [Rim.popAdd P (j:=j+1) (by omega) jh,
            Rim.popAdd (filled a p P) (j:=j+1) (by omega) jh] at b
        have k : pop P (j+1) (upper a p) = pop (filled a p P) (j+1) (upper a p) :=
          popEq fun z v _=>same _ (by unfold zone; omega)
        omega
      · exact fun _ _ _ u v w y=>iff_of_false (s.isolated f g u w y) (s.isolated f g v w y)
      exact fun _ _ i z y d=>False.elim (s.isolated f g i z y d)
    apply tw.eq (n:=2*a+p)
    · intro z q;have := s.inside _ q;unfold strip at this;omega
    intro z q
    by_cases k : zone p (j+1) z
    · unfold zone at k;omega
    have := s.inside _ ((same _ k).mpr q);unfold strip at this;omega
  rw [s.whole (by
    intro z v;apply Classical.byContradiction;exact fun k=>m ⟨z,v,k⟩)]

end
end Current.Delta

