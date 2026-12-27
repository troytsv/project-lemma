import CrestPassLake
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Lake
variable {h n t j : Nat}


inductive Good (f : Nat → Joint) : Tag → Nat → Prop
  | tail {w} (e : (f 4,f 3,f 2,f 1) ∈ final w) : Good f w 4
  | grow {w z n} (l : 4≤n) (e : (z,f (n+2),f (n+1)) ∈ arrows w)
      (d : Good f z n) : Good f w (n+2)

variable {f : Nat → Joint} {w z : Tag}

theorem Good.advance (h : Good f w (n+2)) (b : 4≤n) :
    ∃ z, (z,f (n+2),f (n+1)) ∈ arrows w ∧ Good f z n := by
  cases h with
  | tail _ => omega
  | grow _ e d => exact ⟨_,e,d⟩

theorem next {p q : Joint} {c : Context} (b : ∀ t, c≠.start t) :
    takeTwo p q c=.step (stepAt q (takeOne p c)) := by
  cases c with
  | start s => exact False.elim (b _ rfl)
  | _ => rfl

theorem middle {c : Context} (n : Nat)
    (h : Good f w (3+2*n+1)) (d : c ∈ states w) (b : ∀ t, c≠.start t) :
    CrestRead.inside f Profile.right n (takeOne (f (3+2*n+1)) c)=1 := by
  induction n generalizing c w with
  | zero =>
    change Good f w 4 at h
    cases h with
    | tail e => exact finish d e
    | grow l _ _ => omega
  | succ n ih =>
    have e : 3+2*(n+1)+1=3+2*n+1+2 := by omega
    rw [e] at h ⊢
    obtain ⟨_,u,z⟩:=h.advance (by omega)
    have t:=progress d u
    rw [next b] at t
    rw [CrestRead.inside]
    exact ih z t (by intro _ h;cases h)

theorem firstTwo (n s : Nat) (h : Good f w (3+2*n+3)) (d : Context.start s ∈ states w) :
    CrestRead.inside f Profile.right n (header n f s)=1 := by
  rw [show 3+2*n+3=3+2*n+1+2 by omega] at h
  obtain ⟨_,u,z⟩:=h.advance (by omega)
  exact middle n z (progress d u) (by intro _ h;cases h)

#print axioms firstTwo

end Lake

end
end Screen.DuoPass.FifthHigh
