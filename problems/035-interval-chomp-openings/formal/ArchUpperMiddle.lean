import ArchUpperLift
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Upper
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
theorem eraseMiddle (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (f : Foundation a c k n) (h : Ready a c P) (l : 2≤j) (t : j<n)
    (u : ∀ z, P z → z<4*a+j)
    (d : ∀ z, 2*a≤z → z<3*a → (P z ↔ z≠2*a+j))
    (m : ∀ z, 3*a≤z → z<3*a+k+2 → (P z ↔ z<3*a+j))
    (p : P (2*a+i)) (g : 2≤i) (b : i≤k+1)
    (y : k≤r) (z : r≤k+1) (v : i≠r) (e : min i j %2=0) :
    Answer a c P (2*a+i) (2*a+r) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big
  let Q:=duo a c P (2*a+i) (2*a+r)
  have q:P (2*a+r):=(d _ (by omega) (by omega)).mpr (by omega)
  have stay (x) (a₁ : 2*a≤x) (a₂ : x<3*a) (d₁ : x≠2*a+j) (d₂ : x≠2*a+i) (d₃ : x≠2*a+r) :
      Q x := ⟨⟨(d _ a₁ a₂).mpr d₁,by unfold D;omega⟩,by unfold D;omega⟩
  have leftQ (x) (a₁ : 3*a≤x) (a₂ : x<4*a) : Q x ↔ x<3*a+min i j := by
    by_cases edge : x<3*a+k+2
    · unfold Q duo cut D;rw [m _ a₁ edge];omega
    exact iff_of_false (fun p=>p.2 (by unfold D;omega)) (by omega)
  refine ⟨p,⟨q,by unfold D;omega⟩,f Q ?_⟩
  refine ⟨(h.keep s (by omega)).keep s (by omega),?_,
    stay _ (by omega) (by omega) (by omega) (by omega) (by omega),
    iff_of_true (stay _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (stay _ (by omega) (by omega) (by omega) (by omega) (by omega)),
    (fun a₁ _ _=>stay _ (by omega) (by omega) (by omega) (by omega) (by omega)),
    fun _=>(leftQ _ (by omega) (by omega)).mpr (by omega),?_,?_⟩
  · intro x p₁
    have :=u _ p₁.1.1
    exact Nat.le_of_not_gt fun g=>p₁.2 (by unfold D;omega)
  · have c₁:=popDrop (P:=fun _=>True) (Q:=P) (by omega : 2*a≤2*a+j)
      (by omega : 2*a+j<3*a) trivial (by intro x h₁ h₂;rw [true_and,d _ h₁ h₂])
    rw [popfull (fun _ _ _=>trivial),show 3*a=2*a+a by omega] at c₁
    rw [show 3*a=2*a+a by omega]
    exact double s (by omega) (by omega) p (by omega) (by omega) q (by omega) (by omega)
  rw [popRestrict (t:=3*a+min i j) (P:=fun _=>True) (by omega)
    (by intro x h₁ h₂;rw [true_and,leftQ _ h₁ h₂]),popfull (fun _ _ _=>trivial)]
  omega

theorem Lift.middle (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (f : Foundation a c k n) (h : Lift a c k n j P)
    (p : P (2*a+i)) (g : 1≤i) (b : i<n+j) :
    Play a c off true (cut a c P (2*a+i)) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=h.lo;have :=h.hi;have :=h.even
  by_cases u : i<j ∧ i%2=1
  · have m:=oddReturn s o h.toReady g u.1 u.2 h.even h.hi
      (fun _ l r=>(h.row _ l (by omega)).mpr (by omega))
      (fun _ l r=>(h.row _ (by omega) r).mpr (by omega))
      (fun _ l r=>(h.first _ l (by omega)).mpr r)
    exact .pick m.2.1 m.2.2
  have m:=eraseMiddle s o w f h.toReady h.lo h.hi h.bound h.row
    (fun _ l r=>h.first _ l (by omega)) p (by omega) (by omega) (Nat.le_refl k) (by omega)
    (by omega) (by omega)
  exact .pick m.2.1 m.2.2
#print axioms eraseMiddle
#print axioms Lift.middle
end Upper
end
end Current.Wide.Arch

