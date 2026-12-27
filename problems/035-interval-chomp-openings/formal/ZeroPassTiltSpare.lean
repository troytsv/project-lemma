import ZeroPassTiltWipe
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem FirstY.short (s : Bounds a c k m) (g : Shape a c k m P) (v : FirstY a k t P)
    (e : hs a P%2=1) (p : Head a j P) (l : j<t)
    (h : ∀ i, t<i → i≤m → ¬ P (3*a+(k+i))) :
    ∃ i, j<i ∧ i<t ∧ P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=v.limit s g;have :=p.pos
  apply Classical.byContradiction;intro d
  have c (i) (u : 1≤i) (w : i<t) : CrestPass.hole a P i ↔ i≠j := by
    constructor
    · rintro z rfl;exact z p.live
    intro z b
    by_cases f : i<j
    · exact p.holes _ u f b
    exact d ⟨_,by omega,w,b⟩
  have b (i) (l:t≤i) (u:i<k+t+1) : P (3*a+i) := by
    by_cases z:i≤m
    · exact v.q s g l z
    by_cases r:i≤k
    · exact g.mid _ (by omega) r
    obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (show k≤i by omega)
    exact v.h s g (by omega) (by omega)
  have tail (i) (l:k+t+1≤i) (u:i<a) : CrestPass.hole a P i := by
    obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (show k≤i by omega)
    exact h _ (by omega) (by omega)
  have ha : ¬CrestPass.hole a P a := fun t=>t (by rw [show 3*a+a=4*a by omega];exact g.a0)
  unfold hs at e
  rw [grow _ (by omega : 1≤a),bit0 ha,Nat.add_zero,
    Rim.popAdd _ (j:=k+t+1) (by omega) (by omega),popfull tail,
    Rim.popAdd _ (j:=t) (by omega) (by omega : t≤k+t+1),
    pop0 (l:=t) (r:=k+t+1) (fun i l u p=>p (b i l u)),
    Rim.popAdd _ (j:=j+1) (by omega) (by omega : j+1≤t),
    popfull (l:=j+1) (r:=t) (fun i l u=>(c i (by omega) u).mpr (by omega)),
    grow _ (by omega : 1≤j),bit0 (P:=CrestPass.hole a P) (x:=j) (fun z=>z p.live),
    popfull (l:=1) (r:=j) (fun i l u=>(c i l (by omega)).mpr (by omega))] at e
  omega

#print axioms FirstY.short
end
end Screen.DuoPass.FifthHigh.Slant
