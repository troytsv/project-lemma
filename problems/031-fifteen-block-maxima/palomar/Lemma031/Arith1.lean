module

public import Lemma031.Scalar78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

set_option maxHeartbeats 2400000 in
/-- Two parallel and one adjacent. Repeated pairs in order ab ab ac. -/
theorem scalar1 {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (_dn : 0 ≤ δ) (_du : δ ≤ 9/4)
    (A : Quint δ a X i)
    (B : Quint δ b Y j)
    (C : Quint δ c Z k)
    (D : Quint δ d U l)
    (E : Quint δ e V m)
    (mass : a+b+c+d+e = 126-4*δ)
    (count : i+j+k+l+m ≤ 2)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 38-30*δ)
    (ra : 4*a+2*b+c+X = 129-δ)
    (rb : 4*b+2*a+Y = 129-δ)
    (rc : 4*c+a+Z = 129-δ)
    (rd : 4*d+U = 129-δ)
    (re : 4*e+V = 129-δ) : False := by
  obtain ⟨al,an,au⟩ := A
  obtain ⟨bl,bn,bu⟩ := B
  obtain ⟨cl,cn,cu⟩ := C
  obtain ⟨dl,dx,du'⟩ := D
  obtain ⟨el,en,eu⟩ := E
  have h := chooseTwo count
  repeat' (apply Or.elim h <;> intro h)
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals norm_num at price au bu cu du' eu
  all_goals linarith

end Stars15.Frame78
