import EdgeFinishNeg
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem Endgame.afterH (s : Size a c) (u : Endgame a c P)
    (k : (2*a≤x ∧ x≤2*a+1 ∧ P x ∧ y=2*a+2) ∨ HP a c x y) :
    Endgame a c (duo a c P x y) := by
  have := s.width; have := s.offset
  unfold HP Adj at k
  have same : ∀ i, i<3*a → (duo a c P x y i ↔ P i ∧ x≠i ∧ y≠i) := by
    intro i l; rw [duo_eq]; apply and_congr_right; intro _; unfold Gone D; omega
  refine ⟨(u.shut.after s _).after s _,?_,fun i pi => u.zone i pi.1.1,?_,
    fun h => u.alt ⟨h.1.1.1,h.2.1.1⟩,?_,?_⟩
  · intro i l
    rw [same i (by omega),u.before i l]; exact and_iff_left (by omega)
  · rw [duo_eq,u.tip,same _ (by omega)]
    apply and_congr_right; intro _
    unfold Gone D; omega
  · rw [same _ (by omega),same _ (by omega),same _ (by omega),u.link]
    rcases k with ⟨l,r,p,e⟩|k
    · have w : x=2*a ∨ x=2*a+1 := by omega
      rcases w with rfl|rfl
      · have no : ¬P (2*a+1) := fun q => u.alt ⟨p,q⟩
        simp [e,no]
      have no : ¬P (2*a) := fun q => u.alt ⟨q,p⟩
      simp [e,no]
    rw [and_iff_left (show x≠2*a+2 ∧ y≠2*a+2 by omega),
      and_iff_left (show x≠2*a ∧ y≠2*a by omega),
      and_iff_left (show x≠2*a+1 ∧ y≠2*a+1 by omega)]
  intro i j h
  have v := u.paired i j h
  unfold HP Adj at h
  rw [same i (by omega),same j (by omega),v]
  apply and_congr_right; intro _; omega

theorem Endgame.replyH (s : Size a c) (u : Endgame a c P)
    (l : 2*a≤x) (r : x<2*a+c-1) (p : P x) :
    Return a c (Endgame a c) (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even
  by_cases k : x≤2*a+1
  · have t : P (2*a+2) := by
      have w : x=2*a ∨ x=2*a+1 := by omega
      apply u.link.mpr
      rcases w with rfl|rfl
      · exact .inl p
      exact .inr p
    exact reply t (by unfold D; omega) (u.afterH s (.inl ⟨l,k,p,rfl⟩))
  by_cases j : x=2*a+2
  · subst x
    rcases u.link.mp p with q|q
    · apply reply q (by unfold D; omega)
      rw [swapped]; exact u.afterH s (.inl ⟨by omega,by omega,q,rfl⟩)
    apply reply q (by unfold D; omega)
    rw [swapped]; exact u.afterH s (.inl ⟨by omega,by omega,q,rfl⟩)
  obtain ⟨i,j,h,w⟩ := block (l:=2*a+3) (h:=2*a+c-1) ⟨by omega,r⟩ (by omega)
  have v := u.paired i j h
  have t := u.afterH s (.inr h)
  unfold Adj at h
  rcases w with rfl|rfl
  · exact reply (v.mp p) (by unfold D; omega) t
  apply reply (v.mpr p) (by unfold D; omega)
  rw [swapped]; exact t

theorem endGood (s : Size a c) (st : Strips a c) (e : Support a c)
    (v : Endgame a c P) : Good a c P := by
  have := s.width; have := s.offset
  apply strategy _ _ (show bounded P from ⟨3*a+1,fun _ p => by have := v.zone _ p; omega⟩) v
  intro Q u
  obtain ⟨n,_,_,_,t,_⟩ := u.data s
  refine ⟨safeN s (u.floor s) n,?_⟩
  intro x p
  by_cases h : mark a c (cut a c Q x)
  · exact .inl h
  obtain ⟨l,k⟩ := must s (u.floor s) n t p h
  have m := u.shape s p; unfold initial hole at m
  by_cases j : x≤c
  · exact u.replyA s l j p h
  by_cases y : x<a
  · exact u.replyO s st ⟨by omega,by omega⟩
  have q := u.mid (x:=a) s (by omega) (by omega) (by omega)
  have b := u.mid (x:=a+1) s (by omega) (by omega) (by omega)
  have w := u.mid (x:=a+c+2) s (by omega) (by omega) (by omega)
  by_cases j : x<a+2
  · by_cases k : x=a+1 ∧ Q (2*a)
    · exact solved (u.tip.mpr k.2) (by unfold D; omega)
        (uGood s st e.toBaseSupport (u.toU s ⟨by omega,j⟩ (.inr ⟨rfl,k⟩)))
    apply solved w (by unfold D; omega)
    apply uGood s st e.toBaseSupport
    apply u.toU s ⟨by omega,j⟩
    by_cases l' : x=a
    · exact .inl ⟨by omega,by omega,.inl l'⟩
    exact .inl ⟨by omega,by omega,.inr (fun p => k ⟨by omega,p⟩)⟩
  by_cases r : x≤a+c+1
  · exact solved q (by unfold D; omega) (u.toLeft s e (by omega) r p st)
  by_cases j : x<2*a
  · apply solved q (by unfold D; omega)
    rw [swapped]
    exact uGood s st e.toBaseSupport (u.toU s ⟨by omega,by omega⟩ (.inl ⟨by omega,j,.inl rfl⟩))
  by_cases k : x=3*a
  · subst x
    apply solved b (by unfold D; omega)
    rw [swapped]
    exact uGood s st e.toBaseSupport (u.toU s ⟨by omega,by omega⟩ (.inr ⟨rfl,rfl,u.tip.mp p⟩))
  exact u.replyH s (by omega) (by omega) p

#print axioms endGood

end
end Rim.EdgeFinish
