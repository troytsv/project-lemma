import CFanPaths
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

theorem launchFull (h : ∀ j, j<3 → P (a-3+j) ∧ P (2*a-3+j) ∧ P (p+1+j)) :
    launch a p P .full := by
  obtain ⟨a₀,b₀,c₀⟩ := h 0 (by decide)
  obtain ⟨a₁,b₁,c₁⟩ := h 1 (by decide)
  obtain ⟨a₂,b₂,c₂⟩ := h 2 (by decide)
  simp only [Nat.add_zero] at a₀ b₀
  simp [launch,starts,a₀,a₁,a₂,b₀,b₁,b₂,c₀,c₁,c₂]

theorem entryRed (u : P i) (v : P (a+i)) (t : P (2*a+i))
    (z : P (p+4+i)) (y : ¬P (2*a-(p+3)+i)) : entry a p i P = red := by
  simp [entry,red,u,v,t,z,y]
theorem entryHole (u : ¬P i) (v : ¬P (a+i)) (t : ¬P (2*a+i))
    (z : P (p+4+i)) (y : P (2*a-(p+3)+i)) : entry a p i P = holeX := by
  simp [entry,holeX,u,v,t,z,y]
theorem entryAfter (u : P i) (v : ¬P (a+i)) (t : ¬P (2*a+i))
    (z : P (p+4+i)) (y : P (2*a-(p+3)+i)) : entry a p i P = afterX := by
  simp [entry,afterX,u,v,t,z,y]

theorem Oshape (lo : 4≤p) (w : 4*p+14≤a) :
    Pattern a p (short a p p p) (fun _ => .full) true := by
  constructor
  · apply launchFull
    intro j b; unfold short duo cut ground D; omega
  · intro i b
    have z : entry a p i (short a p p p) = red := by
      apply entryRed <;> unfold short duo cut ground D <;> omega
    simp [links,z]
  · simp [endings]
    unfold short duo cut D; omega

def routeX (j i : Nat) := if i≤j then Mode.full else Mode.x

theorem Xshape (lo : 4≤p) (w : 4*p+14≤a) (b : j<p) :
    Pattern a p (short a p j j) (routeX j) false := by
  constructor
  · rw [routeX,ite_eq_left (by omega)]
    apply launchFull
    intro i u; unfold short duo cut ground D; omega
  · intro i u
    rcases Nat.lt_trichotomy i j with v|rfl|v
    · have z : entry a p i (short a p j j) = red := by
        apply entryRed <;> unfold short duo cut ground D <;> omega
      simp [routeX,ite_eq_left (show i≤j by omega),ite_eq_left (show i+1≤j by omega),links,z]
    · have z : entry a p i (short a p i i) = holeX := by
        apply entryHole <;> unfold short duo cut ground D <;> omega
      simp [routeX,links,z]
    have z : entry a p i (short a p j j) = afterX := by
      apply entryAfter <;> unfold short duo cut ground D <;> omega
    simp [routeX,ite_eq_right (show ¬i≤j by omega),ite_eq_right (show ¬i+1≤j by omega),links,z]
  simp [routeX,ite_eq_right (show ¬p≤j by omega),endings]
  unfold short duo cut ground D; omega

end
end Current.Fan
