import EvenRayCommon
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

/- A single hole at B_j where j≥i-r leaves the low and high odd prefixes
   disjoint in the parity test for any small lower move. -/
theorem support (s : Size a c r m) (u : r<i) (v : i<a)
    (bd : ∀ z, P z → z<2*a)
    (bot' : ∀ z, z<a → (P z ↔ z≠i)) (top' : ∀ z, z<a → T a P z → z<i) :
    Full a c r P := by
  have all (z) (t : z<a) (b : T a P z) (x) (l : x≤z) : P x :=
    (bot' _ (by omega)).mpr (by have := top' _ t b; omega)
  exact ⟨field s bd (fun z t b x l _ => all z t b x l),s.ev,by omega,
    fun _ h => (bot' _ (by omega)).mpr (by omega),all⟩

theorem filled (s : Size a c r m) (u : r<i) (v : i<a) (par : i%2=1)
    (l : i-r≤j) (h : j<r)
    (bd : ∀ z, P z → z<2*a)
    (bot' : ∀ z, z<a → (P z ↔ z≠i)) (top' : ∀ z, z<a → (T a P z ↔ z<i ∧ z≠j)) :
    Loss a c off P := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm
  have f := support s u v bd bot' (fun _ t b => ((top' _ t).mp b).1)
  have bots := botOne v bot'
  have lo : low a r P+1=r-0 := notch (Nat.le_refl 0) (Nat.le_refl r) (Nat.zero_le j) h
    (by intro z _ k; rw [top' z (by omega)]; omega)
  have hi : high a r P=i-r := band (Nat.le_refl r) (by omega)
    (by intro z l' k; rw [top' z k]; omega)
  apply (full f (by omega)).mpr
  refine ⟨by omega,?_,fun q => by have := q.1; omega⟩
  rintro ⟨x,b,e,⟨t,w⟩,_,_⟩
  have rt : right a r P x=i-(r+x) := band (Nat.le_refl (r+x)) (by omega)
    (by intro z l' k; rw [top' z k]; omega)
  have lt : x≤i-r := by omega
  have lf : left a P x=x-0 := popfull (by intro z _ k; rw [top' z (by omega)]; omega)
  omega

theorem oddFirst (s : Size a c r m) (u : r<i) (v : i<a)
    (bd : ∀ z, P z → z<2*a)
    (bot' : ∀ z, z<a → (P z ↔ z≠i)) (top' : ∀ z, z<a → T a P z → z<i)
    (e : pop (T a P) 0 a%2=0) (h : T a P 1) (k : ¬T a P 0) :
    Loss a c off P := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.rm
  have f := support s u v bd bot' top'
  have bots := botOne v bot'
  apply (full f (by omega)).mpr
  have first' (b) (w : first a r P b) : b=1 := by
    have := w.le h
    by_cases q : b=0
    · subst b; exact False.elim (k w.2.1)
    omega
  refine ⟨?_,?_,?_⟩
  · unfold low high; have := add (T a P) (Nat.zero_le _) (by omega : r≤a); omega
  · rintro ⟨x,b,_,_,w,_⟩; have := first' _ w; omega
  · rintro ⟨_,_,b,w,_,_⟩; have := first' _ w; omega

def Block (a r : Nat) (P : Board) := ∀ z, z<2*a+r → P z

theorem Block.seed (g : Block a r P) : Seed a r P := fun _ l _ _ _ => g _ l

theorem Block.wing (g : Block a r P) (s : Size a c r m)
    (u : r<i) (v : i<a) (par : i%2=1)
    (l : i-r≤j) (h : j<r) (w : j≤i-m) : Twin a c P i (a+j) := by
  have := s.am; have := s.mc; have := s.rm
  refine ⟨g _ (by omega),g _ (by omega),by unfold D; omega,by unfold D; omega,?_⟩
  refine filled s u v par l h ?_ (fun _ t => g.seed.base s v (by omega) t) ?_
  · rintro z ⟨⟨_,d⟩,b⟩; unfold D at d b; omega
  · intro z t
    unfold T duo cut D; rw [and_iff_right (g _ (by omega))]; omega

end
end Layers.Ray
