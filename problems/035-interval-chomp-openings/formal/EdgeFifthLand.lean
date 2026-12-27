import CrestPassShape
namespace Current.Wide.Arch.EdgeFifth
open Interval Watch Profile CrestRead CrestPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem landing (s : Size a c k n) (e : n%2=0) (w : n+3≤k)
    (hi : i<k+n) (d : i≤n ∨ k<i) (l : n<j) (u : j≤k)
    (f : Room a c (3*a) P) (z : P (3*a)) (one : ¬P (3*a+1))
    (b : ∀ y, P y → y≤4*a) (a0 : P (4*a) ↔ P (3*a+(k+n)))
    (holes : ∀ y, 2≤y → y<k+n → (hole a P y ↔ y=i ∨ y=j ∨ y=x))
    (alt : i=1 ∧ x=1 ∨ 2≤i ∧ 2≤x ∧ x<k+n ∧ x≠i ∧ x≠j) :
    Loss a c off P := by
  have :=s.big
  refine settled s e w f z one b (by rw [Nat.add_assoc];exact a0) ?_ ?_ ?_
  · rcases alt with h|⟨li,lx,ux,ni,nj⟩
    · rw [popSingle (x:=j) (by omega) (by omega) ((holes _ (by omega) (by omega)).mpr (by omega))
        (by intro y l u p;have :=(holes y l u).mp p;omega)]
      decide
    by_cases p : i<j
    · rw [countThree li p (by omega) lx ux ni nj holes];decide
    rw [countThree (i:=j) (j:=i) (by omega) (by omega) hi lx ux nj ni
      (by intro y l u;rw [holes y l u];omega)]
    decide
  · apply maxTwo (i:=j) (j:=x)
    intro y a b p
    have :=(holes y (by omega) (by omega)).mp p
    omega
  exact .inl (witness (x:=j) (by omega) (by omega)
    ((holes j (by omega) (by omega)).mpr (by omega)))

theorem respond (s : Size a c k n) (e : n%2=0) (w : n+3≤k)
    (lo : 2≤i) (hi : i<k+n) (d : i≤n ∨ k<i) (l : n<j) (u : j≤k)
    (f : Room a c (3*a) P)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n)))))
    (b : ∀ z, P z → z≤4*a+k+1) (a0 : P (4*a) ↔ P (3*a+(k+n)))
    (lx : 2≤x) (ux : x<k+n) (p : P (3*a+x)) :
    Answer a c P (3*a+x) (3*a+1) := by
  have :=s.big;have :=s.sum;have :=s.offset
  have px :=(q x (by omega)).mp p
  have one : P (3*a+1) := (q _ (by omega)).mpr (by omega)
  refine ⟨p,⟨one,by unfold D;omega⟩,?_⟩
  refine landing (x:=x) s e w hi d l u (kept s f (by omega) (by omega))
    ⟨⟨(q 0 (by omega)).mpr (by omega), by unfold D;omega⟩,by unfold D;omega⟩
    (fun h=>h.2 (.inl rfl)) ?_ ?_ ?_ (.inr ⟨lo,lx,ux,px.1,px.2.1⟩)
  · intro y v
    have := b y v.1.1;have :=v.2;unfold D at this;omega
  · exact ⟨fun h=>⟨⟨a0.mp h.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
      fun h=>⟨⟨a0.mpr h.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
  intro y l u
  simp only [CrestPass.hole,duo,cut,q _ (by omega : y<a),D];omega
#print axioms landing
#print axioms respond
end
end Current.Wide.Arch.EdgeFifth
