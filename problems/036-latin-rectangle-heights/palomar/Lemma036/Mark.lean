module

public import Lemma036.Repair
public import Lemma036.ShakeScore

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ}

abbrev Grid (k n : ℕ) := Fin k → Fin n → ℚ

def cluster (T : Grid k n) (x : Fin n) (r R : ℚ) :=
  univ.filter (fun j => |T j x - r| ≤ R)

def Spaced (T : Grid k n) : Prop := ∀ x r R, 0 ≤ R →
  (#(cluster T x r R):ℚ) ≤ 2 + 2*R*k/n

def err (P : Layout k n) (T : Grid k n) (i : Fin k) (x : Fin n) :=
  |((P i x).val:ℚ) - T i x|

def rivals (P : Layout k n) (T : Grid k n) (i : Fin k) (x : Fin n) :=
  (cluster T x (T i x) (2*k+2*err P T i x)).erase i

def hits (P : Layout k n) (T : Grid k n) (ω : Fin k → Leap k) (i : Fin k) (x : Fin n) :=
  (rivals P T i x).filter fun j => shaken P ω j x = shaken P ω i x

def marks (P : Layout k n) (T : Grid k n) (ω : Fin k → Leap k) :=
  univ.filter (fun t : Fin k × Fin n =>
    ¬inside k (P t.1 t.2) ∨ (hits P T ω t.1 t.2).Nonempty)

theorem close_hit {P : Layout k n} {T : Grid k n} {ω : Fin k → Leap k}
    {i j : Fin k} {x : Fin n} (hji : j ≠ i) (h : shaken P ω j x = shaken P ω i x)
    (ht : err P T j x ≤ err P T i x) : j ∈ hits P T ω i x := by
  have di : |((shaken P ω i x).val:ℚ) - (P i x).val| ≤ k :=
    delta_bound _ (ω i)
  have dj : |((shaken P ω j x).val:ℚ) - (P j x).val| ≤ k :=
    delta_bound _ (ω j)
  rw [h] at dj
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hji,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,h⟩
  have near (l : Fin k)
      (hd : |((shaken P ω i x).val:ℚ) - (P l x).val| ≤ k) :
      |((shaken P ω i x).val:ℚ) - T l x| ≤ k + err P T l x :=
    (abs_triangle _ ((P l x).val:ℚ) _).trans (add_le_add_left hd _)
  refine (abs_triangle _ ((shaken P ω i x).val:ℚ) _).trans ?_
  rw [abs_sub_comm (T j x) _]
  linarith only [near j dj,near i di,ht]

theorem marks_cover (P : Layout k n) (T : Grid k n) (ω : Fin k → Leap k) :
    Covers (shaken P ω) (marks P T ω) := by
  intro i j x hij h
  rcases le_total (err P T j x) (err P T i x) with ht|ht
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨j,close_hit hij.symm h.symm ht⟩⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨i,close_hit hij h ht⟩⟩)

theorem one_site {p : Fin n} (hp : inside k p) (q : Fin n) :
    avg (fun a : Leap k => if q = step a p then (1:ℚ) else 0) ≤ 1/(2*k) := by
  have hc : #{a : Leap k | q = step a p} ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact step_inj hp ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  rw [avg,sum_boole]
  have hk : Fintype.card (Leap k) = 2*k := by simp [Leap,mul_comm]
  rw [hk,Nat.cast_mul,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

theorem collision [NeZero k] (P : Layout k n) {i j : Fin k} {x : Fin n}
    (hji : j ≠ i) (hp : inside k (P i x)) :
    avg (fun ω => if shaken P ω j x = shaken P ω i x then (1:ℚ) else 0) ≤ 1/(2*k) := by
  change avg (fun ω : Fin k → Leap k =>
    if step (ω j) (P j x) = step (ω i) (P i x) then (1:ℚ) else 0) ≤ _
  rw [ave_pair hji (fun a b : Leap k =>
    if step a (P j x) = step b (P i x) then (1:ℚ) else 0)]
  exact ave_le fun a => one_site hp (step a (P j x))

end LatinGrid
