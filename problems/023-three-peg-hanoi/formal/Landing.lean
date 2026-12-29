import Pilot

namespace EC5
variable {n : Nat}

theorem initial_or_started {s : State n} (r : Reach true s) :
    s = opening n ∨ s.started = true := by
  induction r with
  | initial => exact .inl rfl
  | @play s a h l ih =>
    right
    rcases ih with rfl|e
    · have small : a.1.val = 0 := by
        apply Classical.byContradiction
        intro u
        let i : Fin n := ⟨0,by omega⟩
        have lt : i < a.1 := by change 0 < a.1.val; omega
        exact (l.2.1.1.2 i lt).1 rfl
      simp [step,small]
    · simp [step,e]

def arrival (x y z : Peg) : View 5 :=
  ⟨fun i => if i.val = 4 then y else x, some 4, fun q => z == q, true⟩

def project (hn : 5 < n) (v : View n) : View 5 :=
  ⟨fun i => v.pos ⟨i.val,by omega⟩,
    v.last.bind (fun d => if h : d.val < 5 then some ⟨d.val,h⟩ else none),
    v.ban, v.started⟩

theorem return_key (hn : 5 < n) {s : State n} {a : Move n}
    (r : Reach true s) (sep : ¬aligned s.pos) (l : legal true s a)
    (ret : aligned (step s a).pos) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      project hn (view (step s a)) = arrival x y z := by
  obtain ⟨h4,fresh,diff,_,x,xz,xy,hx⟩ := return_shape hn r sep l ret
  have started : s.started = true := by
    rcases initial_or_started r with rfl|h
    · exact (sep (fun _ _ _ _ => rfl)).elim
    · exact h
  refine ⟨x,a.2,s.pos a.1,xy,xz,diff.symm,?_⟩
  have board : (fun i : Fin 5 => (step s a).pos ⟨i.val,by omega⟩) =
      fun i : Fin 5 => if i.val = 4 then a.2 else x := by
    funext i
    split
    · have e : (⟨i.val,by omega⟩ : Fin n) = a.1 := Fin.ext (show i.val = a.1.val by omega)
      rw [e]
      simp [step,put]
    · exact hx _ (show i.val < 4 by omega)
  unfold project arrival
  simp only [view,board]
  have he : a.1.val < 5 := by omega
  have id4 : (⟨a.1.val, he⟩ : Fin 5) = 4 := Fin.ext h4
  simp [step,started,fresh,he,id4]

end EC5
