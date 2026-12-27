import UpperPassSlots
namespace UpperPass
open Interval Rim
noncomputable section
variable {a c k m x y z i j : Nat} {P Q : Board}

theorem slotMid : slot a k m 15 x ↔ left a k m ≤ x ∧ x < right a k := by
  unfold slot; omega

theorem Code.read (h : Code a k m P z) (t : slot a k m i x) (n : i≠15) :
    z.testBit i ↔ P x := by
  rw [h i (by unfold slot at t; omega),ite_eq_right n]
  exact ⟨fun ⟨y,u,p⟩ => unique u t n ▸ p,fun p => ⟨x,t,p⟩⟩

theorem Code.parity (h : Code a k m P z) :
    z.testBit 15 ↔ pop P (left a k m) (right a k)%2=1 := by
  rw [h _ (by decide),ite_eq_left rfl]

theorem near (s : Frame a c k m) (x : Nat) (lo : left a k m≤x) : right a k≤x+a := by
  have := s.arith
  unfold left at lo
  unfold right
  omega

theorem Code.delete (s : Frame a c k m) (h : Code a k m P z)
    (t : slot a k m i x) (p : P x) (v : z.testBit i) :
    Code a k m (cut a c P x) (Five.deletion z i) := by
  intro j hj
  rw [deleted v hj,h _ hj]
  split
  · subst j
    by_cases e : i=15
    · subst i
      obtain ⟨l,r⟩ := slotMid.mp t
      have := h.parity.mp v
      have := dPop (c:=c) (near s _ l) l r p
      omega
    by_cases live : 15≠i ∧ survive i 15
    · rw [and_iff_left live]
      have eq : pop (cut a c P x) (left a k m) (right a k) = pop P (left a k m) (right a k) := by
        apply popEq; intro y l r
        exact and_iff_left ((exactCut s t (slotMid.mpr ⟨l,r⟩) (.inl e)).mpr live)
      rw [eq]
    rw [pop0 (P:=cut a c P x) (l:=left a k m) (r:=right a k)
      (fun _ l r q => live ((exactCut s t (slotMid.mpr ⟨l,r⟩) (.inl e)).mp q.2))]
    exact iff_of_false (fun h => live h.2) (by decide)
  · rename_i n
    constructor
    · rintro ⟨⟨y,u,q⟩,d⟩
      exact ⟨y,u,q,(exactCut s t u (.inr n)).mpr d⟩
    rintro ⟨y,u,q,d⟩
    exact ⟨⟨y,u,q⟩,(exactCut s t u (.inr n)).mp d⟩

theorem Code.pair (h : Code a k m P z) (eq : ∀ j, j≠15 → ∀ y, slot a k m j y → (Q y ↔ P y))
    (same : pop Q (left a k m) (right a k)%2=pop P (left a k m) (right a k)%2) : Code a k m Q z := by
  intro j hj
  rw [h _ hj]
  split
  · rw [same]
  rename_i n
  exact exists_congr fun _ => and_congr_right fun t => (eq j n _ t).symm

theorem Code.twice (s : Frame a c k m) (h : Code a k m P z)
    (t : slot a k m i x) (p : P x) (v : ¬z.testBit i) :
    ∃ y, slot a k m 15 y ∧ cut a c P x y ∧ Code a k m (duo a c P x y) z := by
  have : i=15 := Classical.byContradiction fun n => v ((h.read t n).mpr p)
  subst i
  obtain ⟨l,r⟩ := slotMid.mp t
  have b := mt h.parity.mpr v
  obtain ⟨y,u,w,q,d⟩ := popOther l r p (by omega)
  have ty := slotMid.mpr ⟨u,w⟩
  have p' := survives (a:=a) (c:=c) q d (Nat.lt_of_lt_of_le w (near s _ l))
  refine ⟨y,ty,p',h.pair ?_ ?_⟩
  · intro j n z m
    have sv : j≠15 ∧ survive 15 j := ⟨n, by simp [survive]⟩
    exact ⟨fun g => g.1.1,fun g => ⟨⟨g,(exactCut s t m (.inr n)).mpr sv⟩,
      (exactCut s ty m (.inr n)).mpr sv⟩⟩
  unfold duo
  have := dPop (c:=c) (near s _ l) l r p
  have := dPop (c:=c) (near s _ u) u w p'
  omega

#print axioms Code.delete
#print axioms Code.twice
end
end UpperPass
