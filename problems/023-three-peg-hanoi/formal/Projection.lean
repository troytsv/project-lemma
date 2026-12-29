import Landing

namespace EC5
variable {n : Nat}

def disk (hn : 5 < n) (i : Fin 5) : Fin n := ⟨i.val,by omega⟩
def up (hn : 5 < n) (a : Move 5) : Move n := (disk hn a.1,a.2)

theorem disk_eq (hn : 5 < n) (i j : Fin 5) :
    disk hn i = disk hn j ↔ i = j := by
  simp [disk,Fin.ext_iff]

theorem last_eq (hn : 5 < n) (v : View n) (d : Fin 5) :
    (project hn v).last = some d ↔ v.last = some (disk hn d) := by
  unfold project
  dsimp only
  cases h : v.last with
  | none => simp
  | some i =>
    by_cases k : i.val < 5
    · simp [k,disk,Fin.ext_iff]
    · have u : i ≠ disk hn d := by
        intro eq
        subst i
        exact k d.isLt
      simp [k,u]

theorem project_after (hn : 5 < n) (v : View n) (a : Move 5) :
    project hn (after v (up hn a)) = after (project hn v) a := by
  have h : ((project hn v).last == some a.1) = (v.last == some (disk hn a.1)) :=
    Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,beq_iff_eq,last_eq])
  have f : (fun i => put v.pos (up hn a) (disk hn i)) =
      put (project hn v).pos a := by
    funext i
    simp only [put,up,disk_eq]
    rfl
  unfold after
  rw [h]
  simp only [project,up] at *
  simp only [disk] at *
  simp [f,a.1.isLt]

theorem stop_eq (hn : 5 < n) {v : View n} (h : aligned v.pos) :
    stop v = true ↔ stop (project hn v) = true := by
  unfold stop
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨s,x,t⟩
    exact ⟨s,x,fun i => t (disk hn i)⟩
  · rintro ⟨s,x,t⟩
    refine ⟨s,x,?_⟩
    intro i
    by_cases hi : i.val < 5
    · exact t ⟨i.val,hi⟩
    · exact (h i (disk hn 4) (by omega) (by exact Nat.le_refl 4)).trans (t 4)

theorem base_iff (v : View n) (a : Move n) :
    base true v a = true ↔ fits v.pos a ∧ (v.last ≠ some a.1 ∨ v.ban a.2 = false) := by
  unfold base
  rw [Bool.and_eq_true,decide_eq_true_iff]
  simp [fits]

theorem small_base (hn : 5 < n) {v : View n} (h : aligned v.pos)
    {a : Move n} (ok : base true v a = true) : ∃ b : Move 5, a = up hn b := by
  have k : a.1.val < 5 := by
    apply Classical.byContradiction
    intro u
    let f := disk hn 4
    have m : f.val = 4 := rfl
    exact (((base_iff v a).mp ok).1.2 f (by omega)).1 (h f a.1 (by omega) (by omega))
  exact ⟨(⟨a.1.val,k⟩,a.2),rfl⟩

theorem base_up (hn : 5 < n) (v : View n) (a : Move 5) :
    base true v (up hn a) = true ↔ base true (project hn v) a = true := by
  rw [base_iff,base_iff,ne_eq,ne_eq,last_eq]
  have f : fits v.pos (up hn a) ↔ fits (project hn v).pos a := by
    constructor
    · intro u
      exact ⟨u.1,fun i k => u.2 (disk hn i) k⟩
    · intro u
      refine ⟨u.1,?_⟩
      intro i hi
      change i.val < a.1.val at hi
      exact u.2 ⟨i.val,by omega⟩ hi
  rw [f]
  rfl

theorem urgent_up (hn : 5 < n) {v : View n} (h : aligned v.pos)
    {a : Move 5} (ok : base true v (up hn a) = true) :
    urgent v (up hn a) = true ↔ urgent (project hn v) a = true := by
  unfold urgent
  rw [decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨j,hj,pe⟩
    change j.val = a.1.val+1 at hj
    by_cases small : j.val < 5
    · exact ⟨⟨j.val,small⟩,hj,pe⟩
    · have ha : (disk hn a.1).val = a.1.val := rfl
      exact (((base_iff _ _).mp ok).1.1
        ((h (disk hn a.1) j (by omega) (by omega)).trans pe)).elim
  · rintro ⟨j,hj,pe⟩
    exact ⟨disk hn j,hj,pe⟩

theorem action_iff (v : View n) (a : Move n) :
    a ∈ actions true v ↔ stop v ≠ true ∧ base true v a = true ∧
    (urgent v a = true ∨ ¬∃ b, base true v b = true ∧ urgent v b = true) := by
  have all (b : Move n) : b ∈ ((List.finRange n).flatMap fun d =>
      (List.finRange 3).map fun t => (d,t)) := by
    exact List.mem_flatMap.mpr ⟨b.1,List.mem_finRange _,List.mem_map.mpr ⟨b.2,List.mem_finRange _,rfl⟩⟩
  unfold actions
  dsimp only
  split
  · rename_i e
    simp [e]
  · rename_i e
    simp only [List.mem_filter,all,true_and,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,List.any_eq_true,e,Bool.false_eq_true,not_false_eq_true]

theorem action_up (hn : 5 < n) {v : View n} (h : aligned v.pos) (a : Move 5) :
    up hn a ∈ actions true v ↔ a ∈ actions true (project hn v) := by
  have existsUrgent :
      (∃ b, base true v b = true ∧ urgent v b = true) ↔
      (∃ b, base true (project hn v) b = true ∧ urgent (project hn v) b = true) := by
    constructor
    · rintro ⟨c,m,u⟩
      obtain ⟨b,rfl⟩ := small_base hn h m
      exact ⟨b,(base_up hn v b).mp m,(urgent_up hn h m).mp u⟩
    · rintro ⟨b,m,u⟩
      have r := (base_up hn v b).mpr m
      exact ⟨up hn b,r,(urgent_up hn h r).mpr u⟩
  rw [action_iff,action_iff,existsUrgent,ne_eq,ne_eq,stop_eq hn h]
  by_cases ok : base true v (up hn a) = true
  · rw [urgent_up hn h ok,base_up]
  · exact ⟨fun z => (ok z.2.1).elim,fun z => (ok ((base_up hn _ _).mpr z.2.1)).elim⟩

theorem physical_project (hn : 5 < n) {s : State n} (r : Reach true s)
    (h : aligned s.pos) (a : Move n) :
    legal true s a ↔ ∃ b ∈ actions true (project hn (view s)), a = up hn b := by
  rw [←exact_moves r.coherent]
  constructor
  · intro l
    obtain ⟨b,e⟩ := small_base hn (v:=view s) h ((action_iff _ _).mp l).2.1
    subst a
    exact ⟨b,(action_up hn (v:=view s) h b).mp l,rfl⟩
  · rintro ⟨b,m,rfl⟩
    exact (action_up hn (v:=view s) h b).mpr m

end EC5
