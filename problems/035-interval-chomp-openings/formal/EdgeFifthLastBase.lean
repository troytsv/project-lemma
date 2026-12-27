import EdgeFifthLineLoss
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def foot (a c : Nat) : Board := fun z=> Physical.Board a c z ∧ z≤4*a ∧ z≠3*a+1 ∧ z≠4*a-1

theorem footPhys {z : Nat} (s : Bounds a c k m) (h : 2*a≤z) : Physical.Board a c z := by
  rw [show z=2*a+(z-2*a) by omega];exact fullAfter s.region (by omega) _

theorem footRoom (s : Bounds a c k m) (t : inside (4*a+k+2) (5*a-1) W) :
    Room a c (3*a) (augment (foot a c) W) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  refine frontRoom s.region (by omega) ⟨?_,?_,?_⟩
  · rintro z (g|g)
    · exact g.1
    exact footPhys s (by have :=t z g;omega)
  · intro z g b; exact .inl ⟨b,by omega⟩
  intro z g y b d
  by_cases e : y=z
  · rwa [e]
  unfold D at d
  rcases g with g|g
  · exact .inl ⟨b,by have :=g.2;omega⟩
  have :=t z g
  exact .inl ⟨b,by omega⟩

theorem footTop (s : Bounds a c k m) : foot a c (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  exact ⟨footPhys s (by omega),by omega⟩

theorem footBase (s : Bounds a c k m) : Last a c k m (foot a c) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have f:=footRoom (W:=fun _=>False) s (by intro z h;contradiction)
  rw [show augment (foot a c) (fun _=>False)=foot a c by funext z;simp [augment]] at f
  refine ⟨f,?_,fun _ v=>v.2.1⟩
  intro z h
  have w:=footTop s
  simp only [w,or_true,and_true]
  unfold foot
  rw [and_iff_right (footPhys s (by omega))];omega

theorem bottom (x : Nat) (h : W x) : ∃ z, W z ∧ ∀ y, W y → z≤y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases y : ∃ y, W y ∧ y<x
    · obtain ⟨j,p,r⟩:=y;exact ih j r p
    exact ⟨x,h,fun z w=>Nat.le_of_not_gt (fun h=>y ⟨z,w,h⟩)⟩

theorem endOdd (s : Bounds a c k m) (t : inside (4*a+k+2) (5*a-1) W)
    (pt : W (4*a+k+u)) (lo : 2≤u) (hi : u≤m-2) (minimum : ∀ z, W z → 4*a+k+u≤z)
    (caseI : (u=m-2 ∧ i=m-3) ∨ (u<m-2 ∧ i=k+u+1)) :
    ¬Loss a c off (cut a c (augment (foot a c) W) (3*a+(k+m-1))) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e
  let P:=cut a c (augment (foot a c) W) (3*a+(k+m-1))
  let R:=cut a c P (3*a+i)
  have q (z) (h : z<a) : P (3*a+z) ↔ z≠1 ∧ z≠k+m ∧ z≠k+m-1 := by
    have ng : ¬W (3*a+z) := fun v=>by have :=t _ v;omega
    simp only [P,cut,augment,ng,or_false,foot,D,footPhys s (by omega : 2*a≤3*a+z),true_and];omega
  have field (z) (h : z<a) : R (3*a+z) ↔ z≠1 ∧ z≠k+m ∧ z≠k+m-1 ∧ z≠i := by
    simp only [R,cut,q _ h,D];omega
  have x : P (3*a+i) := (q i (by omega)).mpr (by omega)
  intro e
  refine (Interval.recursion.mp e).2 ⟨3*a+i,x,Solo.Lane.loss (P:=R) (u:=u) s ?_⟩
  have line : Solo.Line a c k m u R := by
    refine ⟨kept s.toSize (footRoom s t) (by omega) (by omega),lo,hi,
      (field 0 (by omega)).mpr (by omega),fun z=>((field _ (by omega)).mp z).1 rfl,
      (field _ (by omega)).mpr (by omega),⟨⟨.inl (footTop s),by unfold D;omega⟩,by unfold D;omega⟩,
      fun z l r=>(field _ (by omega)).mpr (by omega),?_,?_,
      ⟨⟨.inr pt,by unfold D;omega⟩,by unfold D;omega⟩⟩
    · intro z l r w
      have :=(field _ (by omega)).mp w
      omega
    intro z v
    have d:=v.2;have d':=v.1.2
    unfold D at d d'
    rcases v.1.1 with w|w
    · exact .inl w.2.1
    have :=t z w;have :=minimum z w;omega
  refine ⟨line,?_,?_⟩
  · have g : Solo.mass a k R (m-2)+1=Solo.mass a k P (m-2) := by
      apply Solo.massLoss s x (by omega)
      intro z h;unfold R cut D;apply and_congr_right;intro _;omega
    unfold Solo.mass at g
    rw [popfull (P:=P) (l:=3*a+3) (by
          intro z l r
          obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
          exact (q _ (by omega)).mpr (by omega)),
        popfull (P:=P) (l:=3*a+k+3) (by
          intro z l r
          obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
          exact (q _ (by omega)).mpr (by omega))] at g
    unfold Solo.mass;omega
  intro z l r o
  rw [field _ (by omega),field _ (by omega)];omega
#print axioms endOdd
end
end Screen.DuoPass.EdgeFifth
