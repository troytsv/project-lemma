import MiddleSwitchBareWalk
namespace Screen.Coast.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000


theorem scan (m : Nat) (e : 4≤x) (r : x≤3+2*m) (h : x%2=0)
    (full : ∀ v, x<v → v≤3+2*m → f v=solid)
    (loop : stride solid solid s = s)
    (ready : ∀ t, 3+2*t+1=x → inside f ⟨true,true,true⟩ t (stride solid (f x) s) = 1) :
    inside f ⟨true,true,true⟩ m s = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [inside,full _ (by omega) (by omega)]
    by_cases eq : 3+2*m+1=x
    · rw [eq]; exact ready m eq
    rw [full _ (by omega) (by omega), loop]
    exact ih (by omega) (fun v l u=>full v l (by omega))

theorem plainTop (m : Nat) (w : Plain f i j b (3+2*m)) (u : j≤3+2*m)
    (z : (s,2,tally b (3+2*m)) ∈ tags) :
    inside f ⟨true,true,true⟩ m s = 1 := by
  apply walk w m (by omega)
  have ij:=w.ij
  rw [show tally i (3+2*m)=1 from ite_eq_left (by omega),
    show tally j (3+2*m)=1 from ite_eq_left u]
  exact z

theorem scanEven (m : Nat) (w : Plain f i j (x+1) (x-1)) (l : j<x)
    (e : x%2=0) (u : x≤3+2*m) (blank : f x=behindH)
    (full : ∀ v, x<v → v≤3+2*m → f v=solid) :
    inside f ⟨true,true,true⟩ m 177 = 1 := by
  have := w.li;have :=w.ij
  apply scan m (by omega) u e full (by decide +kernel)
  intro t eq
  rw [blank, show stride solid behindH 177=176 by decide +kernel]
  apply walk w t (by omega)
  rw [show tally i (3+2*t)=1 from ite_eq_left (by omega),
      show tally j (3+2*t)=1 from ite_eq_left (by omega),
      show tally (x+1) (3+2*t)=0 from ite_eq_right (by omega)]
  decide

theorem crossOdd (m : Nat) (w : Plain f i j (x+1) (x-1)) (l : j<x) (e : 5≤x)
    (blank : f x=behindH) (eq : x=3+2*m) :
    inside f ⟨true,true,true⟩ m 178 = 1 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [inside,show 3+2*m+2=x by omega,blank]
    apply walk w m (by omega)
    have :=w.ij
    rw [show tally i (3+2*m)=1 from ite_eq_left (by omega),
        show tally (x+1) (3+2*m)=0 from ite_eq_right (by omega)]
    have g:=w.g (3+2*m+1) (by omega) (by omega)
    have q:=w.q (3+2*m+1) (by omega) (by omega)
    have h:=(w.h (3+2*m+1) (by omega) (by omega)).mpr (by omega)
    by_cases r : j≤3+2*m
    · have y:=q.mpr ⟨by omega,by omega,by omega⟩
      rw [show tally j (3+2*m)=1 from ite_eq_left r]
      generalize f (3+2*m+1)=v at g y h ⊢
      simp only [glyphs,List.mem_cons,List.not_mem_nil,or_false] at g
      rcases g with rfl|rfl|rfl|rfl <;> first | contradiction | decide +kernel
    · have y : (f (3+2*m+1)).q=false := Bool.eq_false_iff.mpr fun z=>(q.mp z).2.2 (by omega)
      rw [show tally j (3+2*m)=0 from ite_eq_right r]
      generalize f (3+2*m+1)=v at g y h ⊢
      simp only [glyphs,List.mem_cons,List.not_mem_nil,or_false] at g
      rcases g with rfl|rfl|rfl|rfl <;> first | contradiction | decide +kernel

theorem scanOdd (m : Nat) (w : Plain f i j (x+1) (x-1)) (l : j<x) (e : 5≤x)
    (p : x%2=1) (u : x+1≤3+2*m) (blank : f x=behindH)
    (half : f (x+1)=Profile.first) (full : ∀ v, x+1<v → v≤3+2*m → f v=solid) :
    inside f ⟨true,true,true⟩ m 179 = 1 := by
  apply scan m (by omega) u (by omega) full (by decide +kernel)
  intro t eq
  rw [half, show stride solid Profile.first 179=178 by decide +kernel]
  exact crossOdd t w l e blank (by omega)

#print axioms scanEven
#print axioms scanOdd
end
end Screen.Coast.Shear

