import StrandPocketLoss
import StrandNarrow

namespace Interval.Strand
noncomputable section
variable {a c x y z : Nat} {P : Board}

def baseRing (a c z : Nat) := z≤c ∨ z=a-1 ∨ z=a ∨ (a+2≤z ∧ z<a+c-2) ∨
    (2*a-c+3≤z ∧ z<2*a)
def midRing (a c z : Nat) := a+c-2≤z ∧ z<2*a-c+3
def capRing (a c z : Nat) := 3*a-c+2≤z ∧ z<3*a
def ribs (a c : Nat) := band (a+c-2) (2*a-c+3)

structure Cradle (a c : Nat) (P : Board) : Prop where
  stock : ∀ z, baseRing a c z → P z
  zone : ∀ z, P z → baseRing a c z ∨ midRing a c z ∨ capRing a c z
  paired : intact (ribs a c) P
  high : pop P (3*a-c+2) (3*a)%2=0

theorem Cradle.start (s : Size a c) : Cradle a c (duo a c (field a c) (2*a) (a+1)) := by
  have := s.line;have :=s.bound;have :=s.even
  have e (z : Nat) : duo a c (field a c) (2*a) (a+1) z ↔
      baseRing a c z ∨ midRing a c z ∨ capRing a c z := by
    rw [duo_eq];unfold field hole Gone D baseRing midRing capRing;omega
  refine ⟨fun z h => (e z).mpr (.inl h),fun z => (e z).mp,?_,?_⟩
  · intro t k
    unfold ribs band at k
    exact iff_of_true ((e t).mpr (.inr (.inl ⟨k.1,k.2.1⟩))) ((e (t+1)).mpr (.inr (.inl (by unfold midRing;omega))))
  rw [popfull (by intro z l r;exact (e z).mpr (.inr (.inr ⟨l,r⟩)))];omega

theorem Cradle.top (s : Size a c) (g : Cradle a c P)
    (p : P x) (q : P y) (u : capRing a c x) (v : capRing a c y) (d : x≠y) :
    Cradle a c (duo a c P x y) := by
  have := s.line;have :=s.bound;have :=s.even
  unfold capRing at u v
  have eq (z : Nat) (l : z<2*a) : duo a c P x y z ↔ P z := by
    rw [duo_eq];exact and_iff_left (by unfold Gone D;omega)
  refine ⟨fun z h => (eq z (by unfold baseRing at h;omega)).mpr (g.stock _ h),
    fun _ j => g.zone _ j.1.1,?_,?_⟩
  · intro t h;have k:=g.paired _ h
    unfold ribs band at h
    rw [eq _ (by omega),eq _ (by omega),k]
  have := dropTwo (a:=a) (c:=c) u.1 u.2 v.1 v.2 p q d (by omega)
  have := g.high;omega

theorem Cradle.rib (s : Size a c) (g : Cradle a c P) (h : ribs a c x) :
    Cradle a c (duo a c P x (x+1)) := by
  have := s.line;have :=s.bound;have :=s.even
  unfold ribs band at h
  have eq (z : Nat) (l : z<2*a) : duo a c P x (x+1) z ↔ P z ∧ z≠x ∧ z≠x+1 := by
    rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  have t : ∀ z, capRing a c z → ¬duo a c P x (x+1) z := by
    intro z k;rw [duo_eq];unfold capRing at k;unfold Gone D;omega
  refine ⟨?_,fun _ j => g.zone _ j.1.1,?_,
    by rw [pop0 (by intro z l r;exact t _ ⟨l,r⟩)]⟩
  · intro z d;have k:=g.stock _ d;unfold baseRing at d
    rw [eq _ (by omega)];exact ⟨k,by omega⟩
  intro t d;have k:=g.paired _ d
  unfold ribs band at d
  rw [eq _ (by omega),eq _ (by omega),k];apply and_congr_right;intro _;omega

theorem Cradle.layers (s : Size a c) (g : Cradle a c P) :
    P (a+c-2) ↔ P (a+c-1) := by
  have := s.line;have := s.bound
  rw [show a+c-1=a+c-2+1 by omega]
  exact g.paired _ (by unfold ribs band;omega)

theorem Cradle.ends (s : Size a c) (g : Cradle a c P) :
    P (2*a-c+1) ↔ P (2*a-c+2) := by
  have := s.line;have := s.bound;have :=s.even
  exact g.paired _ (by unfold ribs band;omega)

theorem Cradle.regular (g : Cradle a c P) {x y : Nat}
    (dead : ∀ z, midRing a c z ∨ capRing a c z → Gone a c x y z) (z : Nat) :
    duo a c P x y z ↔ baseRing a c z ∧ ¬Gone a c x y z := by
  rw [duo_eq]
  exact ⟨fun ⟨h,n⟩ => ⟨(g.zone _ h).resolve_right (fun v => n (dead _ v)),n⟩,
    fun ⟨h,n⟩ => ⟨g.stock _ h,n⟩⟩
#print axioms Cradle.start
#print axioms Cradle.rib
end
end Interval.Strand
