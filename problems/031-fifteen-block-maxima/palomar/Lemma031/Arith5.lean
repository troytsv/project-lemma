module

public import Lemma031.Scalar78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

set_option maxHeartbeats 2400000 in
/-- Path. Repeated pairs in order ab ac bd. -/
theorem scalar5 {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (_dn : 0 ≤ δ) (_du : δ ≤ 9/4)
    (A : Quint δ a X i)
    (B : Quint δ b Y j)
    (C : Quint δ c Z k)
    (D : Quint δ d U l)
    (E : Quint δ e V m)
    (mass : a+b+c+d+e = 126-4*δ)
    (count : i+j+k+l+m ≤ 2)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 38-30*δ)
    (ra : 4*a+b+c+X = 129-δ)
    (rb : 4*b+a+d+Y = 129-δ)
    (rc : 4*c+a+Z = 129-δ)
    (rd : 4*d+b+U = 129-δ)
    (re : 4*e+V = 129-δ)
    (full : Full (fun t => t = 78) a b c d e)
    (iso : Isolated a b c d e (X+Y+Z+U+V) (i+j+k+l+m))
    (ends : Ends a b c d e (X+Y+Z+U+V)) : False := by
  obtain ⟨al,an,au⟩ := A
  obtain ⟨bl,bn,bu⟩ := B
  obtain ⟨cl,cn,cu⟩ := C
  obtain ⟨dl,dx,du'⟩ := D
  obtain ⟨el,en,eu⟩ := E
  have h := chooseTwo count
  repeat' (apply Or.elim h <;> intro h)
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals norm_num at price au bu cu du' eu
  · linarith -- 00000
  · rcases ends.left with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> linarith -- 20000
  · linarith -- 11000
  · linarith -- 10100
  · linarith -- 10010
  · linarith -- 10001
  · rcases ends.left with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> linarith -- 10000
  · rcases ends.right with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> linarith -- 02000
  · linarith -- 01100
  · linarith -- 01010
  · linarith -- 01001
  · rcases ends.right with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> linarith -- 01000
  · linarith -- 00200
  · linarith -- 00110
  · linarith -- 00101
  · rcases iso.ce (by decide) with h|h|h|h|h|h|h <;> linarith -- 00100
  · linarith -- 00020
  · linarith -- 00011
  · rcases iso.de (by decide) with h|h|h|h|h|h|h <;> linarith -- 00010
  · linarith -- 00002
  · have pin : 23*δ = 3 := by
      rcases full with h|h|h|h|h|h|h|h|h|h <;> linarith
    rcases iso.both (by decide) with (h|h)|(h|h)|(h|h)|(h|h)|(h|h) <;> linarith -- 00001

end Stars15.Frame78
