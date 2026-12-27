import UpperPassAlarm
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem owns (s : Frame a c k m) (v : (a+k≤x ∧ x≤a+k+4) ∨ x=2*a-1 ∨
    (2*a+k-1≤x ∧ x<2*a+k+4) ∨ (3*a+k≤x+m ∧ x<3*a+k+4)) :
    ∃ i, i<21 ∧ slot a k m i x := by
  have := s.arith
  rcases v with h|h|h|h
  · exact ⟨x-(a+k),by omega,by unfold slot; omega⟩
  · exact ⟨5,by decide,by unfold slot; omega⟩
  · exact ⟨x+7-(2*a+k),by omega,by unfold slot; omega⟩
  by_cases d : x+m<3*a+k+4
  · exact ⟨x+m+11-(3*a+k),by omega,by unfold slot; omega⟩
  by_cases r : x<3*a+k-1
  · exact ⟨15,by decide,slotMid.mpr (by unfold left right; omega)⟩
  exact ⟨x+17-(3*a+k),by omega,by unfold slot; omega⟩

theorem Band.external (s : Band a c k m P) (f : Pass a c) (ok : ¬burden a k P) (b : Code a k m P z)
    (p : P x) (outside : ¬∃ i, i<21 ∧ slot a k m i x)
    (ih : ∀ y, cut a c P x y → Band a c k m (duo a c P x y) →
      Code a k m (duo a c P x y) z → Lose a c (duo a c P x y)) :
    Win a c (cut a c P x) := by
  have := s.s.arith
  have d := mt (owns s.s (x:=x)) outside
  have := s.roof p
  rcases s.legal.1 _ p with l|r
  · apply replyA f s.toBase _ (s.test.mpr (fun t => ok (.inl t))) l
    by_cases w : P (2*a-1)
    · exact (s.high w).ready s.s
    exact capReady s.s w (.inl s.neat)
  by_cases t : x=a-1
  · subst x; exact tailOut f s.toBase
  by_cases c0 : 2*a≤x
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le c0
    exact s.earlyC f (by omega)
  by_cases u : x<a+k
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤x by omega)
    exact s.earlyB f ok (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+1-c≤x by omega)
  by_cases w : P (2*a-1)
  · exact lastHigh f s.toBase w (s.high w) (by omega) (by omega)
  by_cases h : j≤3
  · have q : Bcount a P%2≠1 := fun t => ok (.inr (.inl ⟨w,t⟩))
    apply Play.pick (x:=a) ⟨s.allB 0 (by omega),by unfold D; omega⟩
    change Lose a c (duo a c P (2*a+1-c+j) a)
    rw [swapped]
    exact s.back f w (by omega) (by omega) h
  obtain ⟨y,t,band,k⟩ := s.mirror w b (by omega) (by omega) p
  exact .pick t (ih y t band k)

end
end UpperPass
