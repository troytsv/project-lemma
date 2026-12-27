import ZeroPassTiltBareRun
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open AtEnd ZeroRead

theorem bare (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (a0 : P (4*a)) (v : ∀ i, m<i → i≤k → P (3*a+i))
    (e : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (p : First a j P) (l : 2≤j) (u : j<m)
    (lo : ∀ i, m-1≤i → i≤m → P (3*a+i))
    (miss : ∀ i, m-1≤i → i≤m → ¬P (3*a+(k+i))) (cap : ∀ z, P z → z≤4*a) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have noV : pop (CrestPass.hole a P) (m+1) (k+1)=0 :=
    pop0 (fun i l u t=>t (v i (by omega) (by omega)))
  have h : weight a k P m%2=0 := by
    have b : ¬CrestPass.hole a P a := fun t=>t (by rwa [show 3*a+a=4*a by omega])
    rw [grow _ (by omega : 1≤a),bit0 b, Nat.add_zero] at e
    unfold weight
    rw [Rim.popAdd _ (j:=k+1) (by omega : 1≤k+1) (by omega),
      Rim.popAdd _ (j:=m+1) (by omega : 1≤m+1) (by omega : m+1≤k+1),noV,Nat.add_zero] at e
    rwa [show k+m+1=a by omega]
  refine readBoard s.toSize s.e (by omega) f q0 cap (by omega) ?_
  intro r b d t w
  rw [noV] at t
  have : b=7 := by simp [rim] at t;omega
  subst b
  rw [onB.mpr a0]
  have eq (i) (b:m-1≤i) (c:i≤m) : joint a k P i=Profile.first := by
    unfold joint
    rw [Nat.add_assoc (3*a) k,onB.mpr (lo i b c),offB.mpr (miss i b c),
      onB.mpr (f.haveAt _ (by omega) (by omega)),onB.mpr (f.haveAt _ (by omega) (by omega))]
    rfl
  rw [←d,growW,growW,growW,eq (3+2*r+2) (by omega) (by omega),eq (3+2*r+3) (by omega) (by omega)] at h
  rw [header,eq _ (by omega) (by omega),eq _ (by omega) (by omega)]
  refine Slant.run r (b:= !(joint a k P (3+2*r+1)).q) p l (fun i l u=>w i l (by omega)) ?_ ?_
  · have g := w (3+2*r+1) (by omega) (by omega)
    simp only [glyphs,List.mem_cons,List.not_mem_nil, or_false] at g
    rcases g with g|g|g|g <;> rw [g] at h ⊢ <;> simp [gap,space,Profile.first] at h
    all_goals first | rw [show weight a k P (3+2*r)%2=0 by omega];decide +kernel
                    | rw [show weight a k P (3+2*r)%2=1 by omega];decide +kernel
  intro b
  unfold joint
  rw [offB.mpr (p.2.2.2 _ (by omega) (by have :=p.2.1;omega))]
  rfl

#print axioms bare
end
end Screen.DuoPass.FifthHigh.Slant
