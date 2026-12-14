module

public import Corners

@[expose] public section

namespace Corners
open Zebra Finset Splice

def near (n : ℕ) (v : Cell 7 n) : Prop :=
  (v.1.val < 2 ∨ 5 ≤ v.1.val) ∧ (v.2.val < 2 ∨ v.2.val+2 ≥ n)
instance (n : ℕ) (v : Cell 7 n) : Decidable (near n v) := by unfold near; infer_instance
def regular (n : ℕ) := univ.filter fun x : Cell 7 n => col x = 1 ∧ ¬near n x
def hubs (n : ℕ) := univ.filter fun x : Cell 7 n =>
  x.1.val=3 ∧ (x.2.val=3 ∨ (n=5 ∧ x.2.val=1))
def pins (n : ℕ) := ∀ y : Cell 7 n, col y = 1 → y ∉ regular n →
  ∃ u : Cell 7 n, ∀ x : Cell 7 n, Move y x → x ∈ hubs n ∨ x = u
instance (n : ℕ) : Decidable (pins n) := by unfold pins; infer_instance
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
theorem pinned : pins 5 ∧ pins 7 ∧
    (regular 5).card=9 ∧ (hubs 5).card=2 ∧ (regular 7).card=16 ∧ (hubs 7).card=1 := by
  decide +kernel

theorem measure {n m k : ℕ} {f : Fin m → Cell 7 n} (p : IsPath Move f) (h : pins n)
    (width : 2*k+2 ≤ m ∨ (2*k+1 ≤ m ∧ ∃ i : Fin m, i.val=0 ∧ col (f i)=0)) :
    k ≤ (regular n).card + 2*(hubs n).card := by
  let z : Fin m := ⟨0,by rcases width with ht|⟨ht,_⟩ <;> omega⟩
  let d := 1 + col (f z)
  have w : col (f z) ≤ 1 := by unfold col; omega
  have high : 2*k+d ≤ m := by
    unfold d
    rcases width with ht|⟨ht,i,hi,he⟩
    · omega
    · have eq : i=z := Fin.ext hi
      have cz : col (f z)=0 := (congrArg (fun t => col (f t)) eq.symm).trans he
      omega
  apply count p (regular n) (hubs n) _ d (by unfold d; omega) high
  · intro i
    have parity (j : ℕ) (hj : j<m) :
        if j%2=0 then col (f ⟨j,hj⟩)=col (f z)
        else col (f ⟨j,hj⟩)+col (f z)=1 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have h' : j<m := by omega
        have e := Splice.flip _ _ (p.2 ⟨j,h'⟩ ⟨j+1,hj⟩ rfl)
        specialize ih h'
        split_ifs at ih ⊢ <;> omega
    have u := parity (2*i.val+d) (by omega)
    have e : d=1+col (f z) := rfl
    split at u <;> omega
  · intro x y z a b c ne
    by_cases hy : y ∈ regular n
    · exact .inl hy
    obtain ⟨u,good⟩ := h y a hy
    rcases good x b with hx|hx
    · exact Or.inr (Or.inl hx)
    rcases good z c with hz|hz
    · exact Or.inr (Or.inr hz)
    exact False.elim (ne (hx.trans hz.symm))

theorem fiveSeven (m : ℕ) : Physical.existsPath 7 5 m ↔ m ≤ 29 := by
  refine ⟨fun h => ?_,fun h => (all7 5 m h).1⟩
  obtain ⟨f,p⟩ := (Physical.sameDomain _ _ _).mp h
  by_contra! hm
  obtain ⟨pin,_,a,b,_,_⟩ := pinned
  have v := measure (k:=14) p pin (.inl (by omega))
  omega

theorem square (m : ℕ) : Physical.existsPath 7 7 m ↔ m ≤ 39 := by
  refine ⟨fun h => ?_,fun h => (all7 7 m h).1⟩
  obtain ⟨f,p⟩ := (Physical.sameDomain _ _ _).mp h
  by_contra! hm
  obtain ⟨_,pin,_,_,a,b⟩ := pinned
  have v := measure (k:=19) p pin (.inl (by omega))
  omega

theorem minority (f : Fin 39 → Cell 7 7) (p : Physical.valid f) : col (f 0)=1 := by
  obtain ⟨_,pin,_,_,a,b⟩ := pinned
  by_contra h
  have x : col (f 0)=0 := by unfold col at *; omega
  have v := measure (k:=19) ((Physical.samePath f).mpr p) pin (.inr ⟨by decide,0,rfl,x⟩)
  omega
#print axioms fiveSeven
#print axioms square
#print axioms minority
end Corners

