import FanFifthWaveLoss
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

theorem odd (s : Bounds a c k m) : oddSide a c k m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  intro i P d f t q stop o
  have go (z) (v:P z) (h:4*a<z) : 4*a+k+i+1≤z ∧ z≤4*a+k+(m-2) := by
    obtain ⟨b,g⟩:=(stop z v).resolve_left (by omega)
    have no:z≠4*a+k+(m-1):=by
      intro eq;subst z
      have h₀:=GapPass.covered s f v (x:=k+m-1) (by omega) (by omega)
      have :=(q _ (by omega)).mp h₀;omega
    omega
  obtain ⟨z,l,h,y⟩:=popPoint (by omega:pop P (4*a+k+i+1) (4*a+k+m)≠0)
  have north:=go z y (by omega)
  rcases d with rfl|rfl
  · refine Wave.loss s ⟨⟨(q _ (by omega)).mpr (by omega),fun v=>by
        have :=(q _ (by omega)).mp v;omega,?_,fun _ l u=>(q _ (by omega)).mpr (by omega)⟩,
      f,?_,t,(q 0 (by omega)).mpr (by omega),fun v=>by have :=(q _ (by omega)).mp v;omega,
      (q 2 (by omega)).mpr (by omega),fun _ l u=>(q _ (by omega)).mpr (by omega),
      fun _ l u=>(q _ (by omega)).mpr (by omega),?_,fun _ l u=>(q _ (by omega)).mpr (by omega),?_⟩
    · intro j l h e;rw [q _ (by omega),q _ (by omega)];omega
    · intro w v;by_cases b:w≤4*a
      · exact .inl b
      have :=go w v (by omega);omega
    · intro j l h;rw [q _ (by omega)];omega
    rw [show 4*a+k+5=4*a+k+4+1 by omega]
    rw [show 4*a+k+m=4*a+k+(m-2)+1+1 by omega,
      grow _ (by omega),bit0 (by intro v;have :=go _ v (by omega);omega),Nat.add_zero] at o
    exact o
  have y₀:P (4*a+k+(m-2)):=by rw [show 4*a+k+(m-2)=z by omega];exact y
  refine Lane.loss (u:=m-2) s ⟨⟨f,by omega,by omega,(q 0 (by omega)).mpr (by omega),
    fun v=>by have :=(q _ (by omega)).mp v;omega,(q _ (by omega)).mpr (by omega),t,
    fun _ l u=>GapPass.covered s f y₀ l u,?_,?_,y₀⟩,?_,?_⟩
  · intro j l h;rw [q _ (by omega)];omega
  · intro w v;by_cases b:w≤4*a
    · exact .inl b
    have :=go w v (by omega);omega
  · have a₁:=popDrop (P:=fun _=>True) (Q:=P) (l:=3*a+3) (r:=3*a+(m-2)+1)
      (x:=3*a+(m-3)) (by omega) (by omega) trivial (by
        intro z l u;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤z)
        rw [q _ (by omega),true_and];omega)
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at a₁
    unfold mass
    rw [popfull (l:=3*a+k+3)];omega
    intro z l u;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤z)
    exact (q _ (by omega)).mpr (by omega)
  intro j l h e;rw [q _ (by omega),q _ (by omega)];omega

theorem splitDone (s : Bounds a c k m) : SideLaw a c k m := splitLaw s (even s) (odd s)
#print axioms splitDone

end
end Screen.DuoPass.FanFifth
