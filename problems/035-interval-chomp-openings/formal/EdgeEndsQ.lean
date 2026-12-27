import EdgeEndsAbove
namespace EdgeEnds
open Interval Rim EdgePass
noncomputable section
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

def code1 (q : Nat) := q=1 ∨ q=2 ∨ q=7 ∨ twoBit q
instance (q : Nat) : Decidable (code1 q) := by unfold code1; infer_instance
def testQ (q j : Nat) : Bool := decide (occurs q j → Five.small 7 (q-2^j) →
  (normal q → code1 (q-2^j)) ∧ (twoBit q → normal (q-2^j)))

theorem stepsQ : (List.range 64).all (fun q => (List.range 5).all (testQ q)) := by
  decide +kernel

theorem moveQ (s : Size a c) (l : a-3≤x) (r : x<a+2) (p : P x)
    (ok : Five.small 7 (back a (cut a c P x))) :
    (normal (back a P) → code1 (back a (cut a c P x))) ∧
    (twoBit (back a P) → normal (back a (cut a c P x))) := by
  let j := x-(a-3)
  have hj : j<5 := by unfold j; omega
  have eq : a-3+j=x := by unfold j; omega
  have k := List.all_eq_true.mp stepsQ _ (List.mem_range.mpr (backBound P a))
  have m := List.all_eq_true.mp k j (List.mem_range.mpr hj)
  unfold testQ at m
  have e := eraseOne s j hj (P:=P) (eq.symm ▸ p)
  rw [eq] at e
  rw [e] at ok ⊢
  exact of_decide_eq_true m ((hasQ s j (by omega)).mp (eq.symm ▸ p)) ok

theorem countF (h : front P=7) : bit P 0 + bit P 1 + bit P 2 = 3 := by
  obtain ⟨x,y,z⟩ := (front7 P).mp h
  rw [bit1 x,bit1 y,bit1 z]

theorem night (s : Size a c) (h : back a P < 32) : ¬ P (a+2) := by
  intro p
  have := s.offset
  unfold back at h
  rw [bit1 p] at h
  omega

theorem onF (h : front P=7) : P 1 := ((front7 P).mp h).2.1

theorem vanish (s : Size a c) (u : Shut a c P) (z : Z a c P%2=1)
    (h : back a P<32) :
    ∃ y, 3≤y ∧ y<c+1 ∧ P y ∧ Z a c (cut a c P y)=0 := by
  have := s.width; have := s.offset
  obtain ⟨t,l,r,p,w⟩ := popMin (show Z a c P≠0 by omega)
  have ne : t≠a+2 := fun v => night s h (v ▸ p)
  refine ⟨t-a,by omega,by omega,u _ _ (.inl (by omega)) p (by unfold D; omega),?_⟩
  apply pop0; intro i j k d
  have e := d.2; unfold D at e
  exact w _ j (by omega) d.1

theorem Clear.after (u : Clear a c P) (x : Nat) : Clear a c (cut a c P x) :=
  fun z q => u z q.1

theorem clearTerminal (s : Size a c) (u : Clear a c P) (h : front P=7)
    (n : N c P%2=1) (mode : level (back a P) (O a c P)) (k : back a P<16) :
    Good a c (cut a c P 1) := by
  have := s.width; have := s.offset
  have f := (front7 P).mp h
  have g : front (cut a c P 1)=5 := (front5 _).mpr
    ⟨survives f.1 (by decide) (by omega),fun t => t.2 (.inl rfl),
      survives f.2.2 (by decide) (by omega)⟩
  have b : back a (cut a c P 1)=back a P := by
    have m := night s (by omega : back a P<32)
    have p : ¬P (a+1) := by intro w; unfold back at k; rw [bit1 w] at k; omega
    unfold back
    rw [bit0 (show ¬cut a c P 1 (a+2) from fun d => m d.1),
      bit0 (show ¬cut a c P 1 (a+1) from fun d => p d.1),bit0 p,bit0 m,
      bits (by omega),bits (by omega),bits (by omega),bits (by omega)]
    repeat' first | split | omega
  have w : W a c (cut a c P 1)=0 := by
    apply pop0; intro z i j q
    have e := u _ q.1; unfold plain at e; omega
  apply terminal s
  refine ⟨⟨?_,.inr g,?_⟩,by omega,?_,by rw [w],fun j => False.elim (j w)⟩
  · intro z q
    have e := u _ q.1; unfold plain at e
    have l := q.2; unfold D at l
    unfold high middle; omega
  · rw [show N c (cut a c P 1)=N c P from cPop (by omega) (by omega)]; exact n
  rw [b,show O a c (cut a c P 1)=O a c P from cPop (by omega) (by omega)]; exact mode
#print axioms clearTerminal
#print axioms moveQ
end
end EdgeEnds
