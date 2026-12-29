import Routes

namespace EC5.Sample

/-- The seven states to which the rest of the sample may return. -/
def inner : List (View 5) := [v0,v3,v6,v22,v25,v41,v44]

/-- Explicit open obligations for the sampled draw argument. -/
def frontier : List (View 5) :=
  [v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,
   v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38]

def holds (xs : List (View 5)) (u : View 5) := xs.any (same u)
theorem holds_iff (xs : List (View 5)) (u : View 5) : holds xs u = true ↔ u ∈ xs := by
  simp only [holds,List.any_eq_true,same_iff]
  constructor
  · rintro ⟨a,m,rfl⟩
    exact m
  · exact fun h => ⟨_,h,rfl⟩

def outside (t : View 5 × List (View 5)) :=
  if holds inner t.1 then frontier else frontier ++ inner

set_option maxHeartbeats 5000000

theorem exits : sampled.all (fun t => t.2.all (holds (outside t))) = true := by
  decide +kernel

theorem middle : inner.all (fun v => sampled.any (fun t => same v t.1)) = true := by
  decide +kernel

def Needs : Prop :=
  ∀ t : State 5, Reach true t → view t ∈ frontier → Draw true t

private theorem cover {s : State 5} {dst : List (View 5)}
    (m : (view s,dst) ∈ sampled) {w} (inD : w ∈ dst) :
    w ∈ outside (view s,dst) :=
  (holds_iff _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp exits _ m) _ inD)

theorem inner_draw (pend : Needs) {s : State 5} (r : Reach true s)
    (h : view s ∈ inner) : Draw true s := by
  have e := List.all_eq_true.mp middle _ h
  obtain ⟨⟨v,dst⟩,m,eq⟩ := List.any_eq_true.mp e
  change same (view s) v = true at eq
  have he : view s = v := (same_iff _ _).mp eq
  subst v
  apply local_draw (dst:=dst) r (List.all_eq_true.mp checked _ m)
  intro u hu i
  apply pend _ hu
  simpa [outside,(holds_iff inner (view s)).mpr h] using cover m i

theorem draw_if (pend : Needs) {s : State 5} {dst : List (View 5)}
    (r : Reach true s) (m : (view s,dst) ∈ sampled) : Draw true s := by
  by_cases h : view s ∈ inner
  · exact inner_draw pend r h
  · apply local_draw (dst:=dst) r (List.all_eq_true.mp checked _ m)
    intro u hu i
    have e : holds inner (view s) ≠ true := mt (holds_iff _ _).mp h
    have k : view u ∈ frontier ++ inner := by
      simpa only [outside,ite_eq_right e] using cover m i
    exact (List.mem_append.mp k).elim (pend u hu) (inner_draw pend hu)

theorem target_if (pend : Needs) :
    Draw true (opening 5) ∧
    ∀ x y z : Peg, x ≠ y → x ≠ z → y ≠ z →
      Arrived (arrival x y z) ∧
      ∀ s, Reach true s → view s = arrival x y z → Draw true s := by
  refine ⟨inner_draw pend .initial List.mem_cons_self,?_⟩
  intro x y z a b c
  refine ⟨reachable x y z a b c,?_⟩
  intro s r e
  obtain ⟨dst,m,_⟩ := landing_row x y z a b c
  exact draw_if pend (dst:=dst) r (by rwa [e])

end EC5.Sample
