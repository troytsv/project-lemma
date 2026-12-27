import CoastPassEarly
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000

variable {g : Nat → Slot}

theorem afterDrop (r : Nat) (h : t=10 ∨ t=11)
    (z : ∀ i, n<i → i≤n+(1+2*r) → g i=both) :
    outside n g r t = 15 := by
  induction r generalizing t with
  | zero =>
    rw [outside,z _ (by omega) (by omega)]
    rcases h with rfl | rfl <;> decide +kernel
  | succ r ih =>
    rw [outside,z _ (by omega) (by omega),z _ (by omega) (by omega)]
    apply ih _ (fun i l u=>z _ l (by omega))
    rcases h with rfl | rfl <;> decide +kernel

theorem beforeDrop (r : Nat) (h : t=3 ∨ t=12)
    (l : n<j) (u : j≤n+(1+2*r)) (d : g j=lit)
    (z : ∀ i, n<i → i≤n+(1+2*r) → i≠j → g i=both) :
    openAt solid solid solid (outside n g r t)=216 := by
  induction r generalizing t with
  | zero =>
    rw [outside,show n+1=j by omega,d]
    rcases h with rfl | rfl <;> decide +kernel
  | succ r ih =>
    rw [outside]
    by_cases v : n+(1+2*r+2)=j
    · rw [v,d,z _ (by omega) (by omega) (by omega),
          afterDrop r _ (fun i b w=>z i b (by omega) (by omega))]
      · decide +kernel
      rcases h with rfl | rfl <;> decide +kernel
    rw [z _ (by omega) (by omega) v]
    by_cases w : n+(1+2*r+1)=j
    · rw [w,d,afterDrop r _ (fun i b y=>z i b (by omega) (by omega))]
      · decide +kernel
      rcases h with rfl | rfl <;> decide +kernel
    rw [z _ (by omega) (by omega) w]
    apply ih _ (by omega) (fun i b y e=>z i b (by omega) e)
    rcases h with rfl | rfl <;> decide +kernel

theorem center (s : Size a c k n) (ev : n%2=0) (f : Room a c b P)
    (b₀ : 4*a<b) (v : n<j) (w : j≤k) :
    Answer a c P (3*a+j) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  refine CrestRead.start s ev f (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (by intro z u; unfold D;omega) ?_
  intro r m l u
  let R := duo a c P (3*a+j) (3*a+1)
  have t : tip a R=⟨true,true,true⟩ := by
    simp only [tip,R,Tip.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals apply yesPair f <;> try unfold D
    all_goals omega
  have x : slot a R j=lit := by
    simp only [slot,R,lit,Slot.mk.injEq]
    exact ⟨noPair (.inl (.inl rfl)),yesPair f (by omega) (by omega)
      (by unfold D;omega) (by unfold D;omega)⟩
  have z : ∀ i, n<i → i≤n+(1+2*r) → i≠j → slot a R i=both := by
    intro i p q h
    simp only [slot,R,both,Slot.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals apply yesPair f <;> try unfold D
    all_goals omega
  have g : ∀ i, 2≤i → i≤3+2*m+3 → joint a k R i=solid := by
    intro i p q
    simp only [joint,R,solid,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    all_goals apply yesPair f <;> try unfold D
    all_goals omega
  have h : joint a k R 1=behindH := by
    simp only [joint,R,behindH,Joint.mk.injEq]
    all_goals repeat' apply And.intro
    · exact noPair (.inr (.inl rfl))
    all_goals apply yesPair f <;> try unfold D
    all_goals omega
  rw [t,header,g _ (by omega) (by omega),g _ (by omega) (by omega),
    g _ (by omega) (by omega),beforeDrop r (.inl rfl) v (by omega) x z]
  exact constant (v:=solid) (w:=behindH) (by decide +kernel) (by decide +kernel)
    h fun i b e=>g i b (by omega)
#print axioms center
end
end Current.Wide.Arch.CoastPass
