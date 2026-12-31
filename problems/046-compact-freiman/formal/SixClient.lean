import SixModel

/- A downstream check using the labels as a literal list, equality of sum
   vectors, a reverse-order dot product and two independently indexed powers. -/
namespace SixClient
set_option autoImplicit false

def source (i : Fin 6) : Int :=
  (([0, 3, 4, 5, 10, 16] : List Int)[i.val]?).getD 0

def Corresponds {d : Nat} (F : Fin 6 → Fin d → Int) : Prop :=
  (∀ i j, F i = F j → i = j) ∧
  ∀ i j k l, source i + source j = source k + source l ↔
    (fun t => F i t + F j t) = (fun t => F k t + F l t)

noncomputable def total (d : Nat) (x a : Fin d → Int) : Int :=
  Nat.rec (motive := fun n => (Fin n → Int) → (Fin n → Int) → Int)
    (fun _ _ => 0)
    (fun _ rest v u => rest (fun i => v i.succ) (fun i => u i.succ) + v 0 * u 0)
    d x a

def Full {d : Nat} (F : Fin 6 → Fin d → Int) : Prop :=
  ∀ (a : Fin d → Int) (b : Int), (∀ i, total d (F i) a = b) → a = (fun _ => 0)

def Within (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat) : Prop :=
  ∀ t i, 0 ≤ F i t ∧ F i t ≤ (2 : Int)^(e t)

theorem labels : ∀ i : Fin 6, source i = SixModel.label i := by decide +kernel

theorem correspondence {d : Nat} (F : Fin 6 → Fin d → Int) :
    Corresponds F ↔ SixModel.Iso F := by
  unfold Corresponds SixModel.Iso
  simp only [labels]
  constructor
  · rintro ⟨inj, h⟩
    exact ⟨inj, fun i j k l => ⟨fun he t => congrFun ((h i j k l).mp he) t,
      fun he => (h i j k l).mpr (funext he)⟩⟩
  · rintro ⟨inj, h⟩
    exact ⟨inj, fun i j k l => ⟨fun he => funext ((h i j k l).mp he),
      fun he => (h i j k l).mpr (congrFun he)⟩⟩

theorem total_eq (d : Nat) (x a : Fin d → Int) :
    total d x a = SixModel.dot d a x := by
  induction d with
  | zero => rfl
  | succ n ih =>
    change total n (fun i => x i.succ) (fun i => a i.succ) + x 0 * a 0 =
      a 0 * x 0 + SixModel.dot n (fun i => a i.succ) (fun i => x i.succ)
    rw [ih, Int.mul_comm (x 0) (a 0), Int.add_comm]

theorem full_iff {d : Nat} (F : Fin 6 → Fin d → Int) :
    Full F ↔ SixModel.Spans F := by
  unfold Full SixModel.Spans
  simp only [total_eq]
  exact ⟨fun h a b hb => congrFun (h a b hb), fun h a b hb => funext (h a b hb)⟩

theorem box_iff (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat) :
    Within F e ↔ SixModel.Box F (e 0) (e 1) := by
  constructor
  · intro h i
    exact ⟨(h 0 i).1, (h 0 i).2, h 1 i⟩
  · intro h
    exact Fin.forall_fin_two.mpr
      ⟨fun i => ⟨(h i).1, (h i).2.1⟩, fun i => (h i).2.2⟩

theorem literal_rank :
    (∀ i j, source i = source j → i = j) ∧
    (∃ F : Fin 6 → Fin 2 → Int, Corresponds F ∧ Full F) ∧
    (∀ (d : Nat) (F : Fin 6 → Fin d → Int), Corresponds F → Full F → d ≤ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    rw [labels, labels] at h
    exact SixModel.distinct i j h
  · exact ⟨SixModel.plane, (correspondence _).mpr SixModel.plane_iso,
      (full_iff _).mpr SixModel.plane_spans⟩
  · intro d F h s
    exact SixModel.rank_two.2 d F ((correspondence F).mp h) ((full_iff F).mp s)

theorem literal_cost :
    (∃ (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat),
      Corresponds F ∧ Within F e ∧ e 0 + e 1 = 4) ∧
    (∀ (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat),
      Corresponds F → Within F e → 4 ≤ e 0 + e 1) := by
  constructor
  · exact ⟨SixModel.plane, fun _ => 2, (correspondence _).mpr SixModel.plane_iso,
      (box_iff SixModel.plane (fun _ => 2)).mpr SixModel.exact_cost.1.2, rfl⟩
  · intro F e h b
    exact SixModel.cost_lower F (e 0) (e 1) ((correspondence F).mp h) ((box_iff F e).mp b)

theorem printed_budget :
    ¬ ∃ (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat),
      Corresponds F ∧ Within F e ∧ e 0 + e 1 ≤ 6-2-1 := by
  rintro ⟨F, e, h, b, small⟩
  have large := literal_cost.2 F e h b
  omega

/- Adverse example. Project by (2,1), translate by -1 and keep a zero
   second coordinate. The image is injective but creates 0 + 8 = 4 + 4. -/
def folded (i : Fin 6) (t : Fin 2) : Int :=
  if t = 0 then (([3, 0, 2, 4, 5, 8] : List Int)[i.val]?).getD 0 else 0

def cheap (t : Fin 2) : Nat := if t = 0 then 3 else 0

def Forward (F : Fin 6 → Fin 2 → Int) : Prop :=
  ∀ i j k l, source i + source j = source k + source l →
    ∀ t, F i t + F j t = F k t + F l t

private theorem projection : ∀ i, folded i 0 =
    2 * SixModel.plane i 0 + SixModel.plane i 1 - 1 := by decide +kernel

theorem folded_forward : Forward folded := by
  intro i j k l he
  simp only [labels] at he
  have hx := (SixModel.plane_iso.2 i j k l).mp he 0
  have hy := (SixModel.plane_iso.2 i j k l).mp he 1
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [projection]
    omega
  · rfl

theorem spurious :
    source 1 + source 5 ≠ source 3 + source 3 ∧
    ∀ t, folded 1 t + folded 5 t = folded 3 t + folded 3 t := by decide +kernel

theorem adverse :
    (∀ i j, folded i = folded j → i = j) ∧ Forward folded ∧
    Within folded cheap ∧ cheap 0 + cheap 1 = 3 ∧ ¬ Corresponds folded := by
  have hinj : ∀ i j, folded i 0 = folded j 0 → i = j := by decide +kernel
  refine ⟨fun i j h => hinj i j (congrFun h 0), folded_forward, ?_, by decide, ?_⟩
  · unfold Within
    decide +kernel
  · intro h
    exact spurious.1 ((h.2 1 5 3 3).mpr (funext spurious.2))

theorem forward_bound_false :
    ¬ (∀ (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat),
      (∀ i j, F i = F j → i = j) → Forward F → Within F e → 4 ≤ e 0 + e 1) := by
  intro h
  have small := h folded cheap adverse.1 adverse.2.1 adverse.2.2.1
  exact (by decide : ¬ 4 ≤ cheap 0 + cheap 1) small

end SixClient

#print axioms SixModel.unit_minor
#print axioms SixModel.hyperplane
#print axioms SixModel.rank_two
#print axioms SixModel.exact_cost
#print axioms SixModel.counterexample
#print axioms SixClient.literal_rank
#print axioms SixClient.literal_cost
#print axioms SixClient.printed_budget
#print axioms SixClient.adverse
#print axioms SixClient.forward_bound_false
