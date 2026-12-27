import EvenRayBase
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

def Seed (a r : Nat) (P : Board) :=
  ∀ z, z<2*a+r → z+1≠a+r → z≠2*a → z+1≠2*a+r → P z

theorem Seed.rowA (g : Seed a r P) (s : Size a c r m) (lt : x<a) : P x := by
  have := s.rm
  exact g _ (by omega) (by omega) (by omega) (by omega)

theorem Seed.rowB (g : Seed a r P) (s : Size a c r m) (lt : x<a) (v : x+1≠r) : P (a+x) := by
  have := s.rm
  exact g _ (by omega) (by omega) (by omega) (by omega)

theorem Seed.base (g : Seed a r P) (s : Size a c r m) (v : i<a) (u : a≤y)
    (t : x<a) : duo a c P i y x ↔ x≠i := by
  unfold duo cut D
  rw [and_iff_right (g.rowA s t)]
  omega

theorem Seed.lowZero (g : Seed a r P) (s : Size a c r m) (l : r≤j) (u : j<a) :
    Twin a c P 0 (a+j) := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.mc
  refine ⟨g.rowA s (by omega),g.rowB s u (by omega),by unfold D; omega,by unfold D; omega,?_⟩
  let W := duo a c P 0 (a+j)
  have bot' (z) (t : z<a) : W z ↔ z≠0 := g.base s (by omega) (by omega) t
  have top' (z) (t : z<a) : T a W z ↔ r≤z ∧ z≠j := by
    unfold T W duo cut D
    constructor
    · rintro ⟨⟨_,_⟩,_⟩; omega
    rintro ⟨_,_⟩; exact ⟨⟨g.rowB s t (by omega),by omega⟩,by omega⟩
  have spl : Split a c r W := by
    refine ⟨field s ?_ ?_,?_⟩
    · rintro z ⟨⟨_,d⟩,_⟩; unfold D at d; omega
    · intro z t h x _ _; rw [top' z t] at h; rw [bot' x (by omega)]; omega
    · intro i l' h; rw [top' i (by omega)] at h; omega
  have bots := botOne (by omega) bot'
  have lo : low a r W=0 := pop0 (by intro z _ t; rw [top' z (by omega)]; omega)
  have hi : high a r W+1=a-r := notch (Nat.le_refl r) (Nat.le_refl a) l u
    (by intro z h t; rw [top' z t]; omega)
  exact (Layers.loss spl).mpr (.inl ⟨by omega,by omega,by omega⟩)

theorem Seed.ladder (g : Seed a r P) (s : Size a c r m)
    (l : r<j) (u : j<a) (e : j%2=0) : Twin a c P 1 j := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.mc; have := s.rm
  refine ⟨g.rowA s (by omega),g.rowA s u,by unfold D; omega,by unfold D; omega,?_⟩
  let W := duo a c P 1 j
  have bot' (z) (t : z<a) : W z ↔ z≠1 ∧ z≠j := by
    unfold W duo cut D; rw [and_iff_right (g.rowA s t)]; omega
  have top' (z) (t : z<a) : T a W z ↔ z=0 ∨ (r+1≤z ∧ z<j) := by
    unfold T W duo cut D
    constructor
    · rintro ⟨⟨_,_⟩,_⟩; omega
    intro f; exact ⟨⟨g.rowB s t (by omega),by omega⟩,by omega⟩
  have spl : Split a c r W := by
    refine ⟨field s ?_ ?_,?_⟩
    · rintro z ⟨⟨_,d⟩,i⟩; unfold D at d i; omega
    · intro z t h x _ _; rw [top' z t] at h; rw [bot' x (by omega)]; omega
    · intro x l' h y _ q b; rw [top' x (by omega)] at h; omega
  have bots : bot a W+2=a := by
    have := two W (Nat.zero_le _) (by omega) (Nat.zero_le _) u (by omega)
      (fun z _ t => bot' z t)
    unfold bot; omega
  have lo : low a r W=1 := popSingle (Nat.zero_le 0) (by omega)
    ((top' 0 (by omega)).mpr (.inl rfl)) (by intro z _ t b; rw [top' z (by omega)] at b; omega)
  have hi : high a r W=j-(r+1) := band (by omega) (by omega)
    (by intro z h t; rw [top' z t]; omega)
  exact (Layers.loss spl).mpr (.inr ⟨by omega,by omega,0,⟨by omega,(top' 0 (by omega)).mpr (.inl rfl),
    fun _ n => False.elim (by omega)⟩,by omega⟩)

end
end Layers.Ray
