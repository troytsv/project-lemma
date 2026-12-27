import Silence

namespace Blocks
open Interval
variable {a c b d n x : Nat} {P Q : Board}

def seg (n : Nat) : Board := fun i => i<n
def suffix (P : Board) (b : Nat) := ∀ i, P (b+i)

theorem translate (a c b i j : Nat) : D a c (b+i) (b+j) ↔ D a c i j := by
  unfold D; omega

theorem reduce (g : suffix P b) (s : Front a c P (b+d) Q) :
    Front a c allPts d (slide b allPts Q) := by
  refine ⟨fun _ _ => trivial,fun i k _ => ⟨trivial,s.2.1 _ (by omega) (g i)⟩,?_⟩
  exact fun j p i _ v => ⟨trivial,s.2.2 _ p.2 _ (g i) ((translate ..).mpr v)⟩

def fill (b : Nat) (P Q : Board) : Board :=
  fun i => (i<b ∧ P i) ∨ (b≤i ∧ Q (i-b))

theorem extend (g : suffix P b) (s : Front a c allPts d Q) :
    Front a c P (b+d) (fill b P Q) := by
  refine ⟨?_,?_,?_⟩
  · rintro i (p|p)
    · exact p.2
    rw [show i=b+(i-b) by omega]
    exact g _
  · intro i h p
    by_cases u : i<b
    · exact .inl ⟨u,p⟩
    exact .inr ⟨by omega,s.2.1 _ (by omega) trivial⟩
  · intro j h i e t
    by_cases u : i<b
    · exact .inl ⟨u,e⟩
    have k := h.resolve_left (by unfold D at t; omega)
    exact .inr ⟨by omega,s.2.2 _ k.2 _ trivial (by unfold D at *; omega)⟩

theorem back (b) (P Q : Board) : slide b allPts (fill b P Q)=Q := by
  funext i; apply propext
  simp [slide,allPts,fill]; omega

theorem advance (s : Silent a c P b) (g : suffix P b) :
    Silent a c P (b+d) ↔ Silent a c allPts d := by
  constructor
  · intro h Q f i u w
    have e := extend g f
    have k : Front a c P b (fill b P Q) :=
      ⟨e.1,fun _ j => e.2.1 _ (by omega),e.2.2⟩
    apply h _ e (b+i) (by omega)
    apply (s.gate.moves k (fun v => v)).mpr
    exact ⟨i,rfl,by rw [back]; exact w⟩
  intro h Q f i u w
  have e : Front a c P b Q := ⟨f.1,fun _ j => f.2.1 _ (by omega),f.2.2⟩
  obtain ⟨j,p,t⟩ := (s.gate.moves e (fun v => v)).mp w
  exact h _ (reduce g f) j (by omega) t

theorem divide (s : Silent a c allPts b) (d : Nat) :
    Silent a c allPts d ↔ Silent a c allPts (d%b) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases z : b=0
    · simp [z]
    by_cases k : d<b
    · rw [Nat.mod_eq_of_lt k]
    have t := advance (d:=d-b) s (fun _ => trivial)
    rw [Nat.add_sub_of_le (by omega : b≤d)] at t
    rw [t,ih _ (by omega),←Nat.mod_eq_sub_mod (by omega : b≤d)]

theorem segment (s : Silent a c allPts b) (n : Nat) :
    Loss a c off (seg (b+n)) ↔ Loss a c off (seg n) := by
  have h : Front a c allPts b (seg (b+n)) :=
    ⟨fun _ _ => trivial,fun _ t _ => by unfold seg; omega,fun _ p _ _ d => by
      unfold seg at *; unfold D at d; omega⟩
  have t : slide b allPts (seg (b+n))=seg n := by
    funext i; apply propext; simp [slide,allPts,seg]
  rw [s.gate.equiv h ⟨b+n,fun _ p => p⟩,t]

theorem lengths (s : Silent a c allPts b) (n : Nat) :
    Loss a c off (seg n) ↔ Loss a c off (seg (n%b)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : b=0
    · simp [z]
    by_cases k : n<b
    · rw [Nat.mod_eq_of_lt k]
    have t := segment s (n-b)
    rw [Nat.add_sub_of_le (by omega : b≤n)] at t
    rw [t,ih _ (by omega),←Nat.mod_eq_sub_mod (by omega : b≤n)]
#print axioms advance
#print axioms lengths
end Blocks
