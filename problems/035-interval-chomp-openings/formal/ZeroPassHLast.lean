import ZeroPassHEven
import CrestPassDawnNext
namespace Screen.DuoPass.FifthHigh.ZeroRead.Spur
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Station.close (s : Bounds a c k m) (p : Station a c k m i P)
    (o : i%2=1) (l : 2≤t) (u : t<a) (d : t≠3) (g : P (3*a+t))
    (x : k+i<t → (t-k)%2=1) :
    ¬Loss a c off (cut a c (play2 a c t 3 P) (3*a+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd;have :=p.hi
  let R:=play2 a c t 3 P
  let W:=cut a c R (3*a+1)
  obtain ⟨f,q,cap,ev,tip⟩:=p.after s (by omega) u d g
  have w : Room a c (3*a) W :=
    ⟨f.toReady.keep s.toSize (by omega),fun z l v=>⟨f.haveAt z l v,by unfold D;omega⟩⟩
  have b (z) (u : z<a) : W (3*a+z) ↔ P (3*a+z) ∧ z≠t ∧ z≠3 ∧ z≠1 := by
    unfold W cut R;rw [q _ u,and_assoc,and_assoc];apply and_congr_right;intro _;unfold D;omega
  have z0 : W (3*a) := (b 0 (by omega)).mpr ⟨p.q0,by omega⟩
  have z1 : ¬W (3*a+1) := fun v=>(b _ (by omega) |>.mp v).2.2.2 rfl
  have z3 : ¬W (3*a+3) := fun v=>(b _ (by omega) |>.mp v).2.2.1 rfl
  have stop (j) (v : W j) : j<4*a := by
    apply Nat.lt_of_not_ge;intro h
    have :=cap j v.1 h;have :=v.2;unfold D at this;omega
  have last : W (3*a+(k+m)) := (b _ (by omega)).mpr
    ⟨p.run _ (by omega) (by omega),by omega⟩
  have rest (z) (lo : 1≤z) (hi : z≤m-2) :
      W (3*a+z) ↔ z≠t ∧ z≠3 ∧ z≠1 := (b _ (by omega)).trans (and_iff_right (p.base _ (by omega)))
  have high : ∀ y, W y → 4*a≤y → 4*a+k<y := by intro y b v;have :=stop _ b;omega
  intro loss
  change Loss a c off W at loss
  by_cases low : t≤m-2
  · apply (Interval.recursion.mp loss).2
    refine ⟨2*a+(m-1),?_⟩
    by_cases ht : t=2
    · exact Dawn.down s w z0 z1 (by rw [rest 2 (by omega) (by omega),rest 3 (by omega) (by omega)];omega)
        (fun z l u=>(rest z (by omega) u).mpr (by omega)) last high
    exact Dawn.downNext s w z0 z1 ((rest 2 (by omega) (by omega)).mpr (by omega)) z3
      (by omega : 4≤t) low (fun j l u=>by rw [rest j (by omega) u];omega) last high
  have few : pop (CrestPass.hole a W) (m+1) (k+1)≤2 := by
    apply CrestPass.maxTwo (i:=t) (j:=t)
    intro z l u h;apply Classical.byContradiction;intro d
    exact h ((b z (by omega)).mpr ⟨p.base _ (by omega),by omega⟩)
  have even : hs a W%2=0 := by
    unfold W R hs; unfold hs at ev
    rw [←Narrow.toggle (by omega) (by omega) ((q 1 (by omega)).mpr ⟨p.q1 s,by omega⟩) c];omega
  let j:=max i (t-k)
  have jlo : 4≤j:=by have :=p.lo;unfold j;omega
  have ju : j<m := by unfold j;omega
  have gap : ¬W (3*a+(k+j)) := by
    intro h;obtain ⟨z,v,_⟩:=(b _ (by omega)).mp h
    have : j=i := by unfold j at *;omega
    rw [this] at z;exact p.gap z
  have run (z) (l : j<z) (u : z≤m) : W (3*a+(k+z)) := by
    unfold j at l;exact (b _ (by omega)).mpr ⟨p.run z (by omega) u,by omega⟩
  have h:= (black s w z0 stop even few jlo ju gap run
    (fun z l u=>by rw [rest _ l u];omega)).mp loss
  unfold j at h;omega

#print axioms Station.close

end
end Screen.DuoPass.FifthHigh.ZeroRead.Spur
