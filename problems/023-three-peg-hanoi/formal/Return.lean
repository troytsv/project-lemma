import Physical

namespace EC5
variable {n : Nat}

def aligned (p : Board n) : Prop :=
  ∀ i j : Fin n, 4 ≤ i.val → 4 ≤ j.val → p i = p j

private theorem other (x y : Peg) : ∃ z : Peg, z ≠ x ∧ z ≠ y := by
  revert x y
  decide

private theorem unique_other (x y z w : Peg) (h : x ≠ y)
    (a : z ≠ x) (b : z ≠ y) (c : w ≠ x) (d : w ≠ y) : z = w := by
  revert x y z w
  decide

private theorem least_off {p : Board n} {x : Peg} (i : Fin n) (h : p i ≠ x) :
    ∃ d : Fin n, p d ≠ x ∧ ∀ j : Fin n, j < d → p j = x := by
  suffices aux : ∀ k : Nat, ∀ a : Fin n, a.val = k → p a ≠ x →
      ∃ d : Fin n, p d ≠ x ∧ ∀ j : Fin n, j < d → p j = x from aux _ i rfl h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ak pa
    by_cases t : ∀ j : Fin n, j < a → p j = x
    · exact ⟨a,pa,t⟩
    · obtain ⟨j,hj,hp⟩ : ∃ j, j < a ∧ p j ≠ x :=
        Classical.byContradiction fun z => t fun j hj => Classical.byContradiction fun u => z ⟨j,hj,u⟩
      exact ih _ (show j.val < k by omega) j rfl hp

theorem separated_live (hn : 0 < n) {s : State n} (sep : ¬ aligned s.pos) :
    ¬ finished s.pos s.started ∧ ∃ a, legal true s a := by
  have live : ¬ finished s.pos s.started := by
    rintro ⟨_,x,h⟩
    exact sep fun i j _ _ => (h i).trans (h j).symm
  refine ⟨live,?_⟩
  have avail : ∃ a, raw true s a := by
    let z : Fin n := ⟨0,hn⟩
    by_cases small : s.last = some z
    · have ex : ∃ i, s.pos i ≠ s.pos z := by
        apply Classical.byContradiction
        intro h
        have h' (i) : s.pos i = s.pos z := Classical.byContradiction fun u => h ⟨i,u⟩
        exact sep fun i j _ _ => (h' i).trans (h' j).symm
      obtain ⟨i,hi⟩ := ex
      obtain ⟨d,hd,below⟩ := least_off i hi
      obtain ⟨q,hq,hq'⟩ := other (s.pos z) (s.pos d)
      refine ⟨(d,q),⟨Ne.symm hq',?_⟩,?_⟩
      · intro j hj
        exact ⟨fun e => hd (e.symm.trans (below j hj)), fun e => hq (e.symm.trans (below j hj))⟩
      · intro e
        exact (hd (congrArg s.pos (Option.some.inj (e.symm.trans small)))).elim
    · obtain ⟨q,hq,_⟩ := other (s.pos z) (s.pos z)
      exact ⟨(z,q), ⟨Ne.symm hq, by intro j hj; exact (Nat.not_lt_zero j.val hj).elim⟩,
        fun e => (small e).elim⟩
  by_cases urgentMove : ∃ b, raw true s b ∧ priority s.pos b
  · obtain ⟨b,hp,hq⟩ := urgentMove
    exact ⟨b,live,hp,Or.inl hq⟩
  · obtain ⟨b,hb⟩ := avail
    exact ⟨b,live,hb,Or.inr urgentMove⟩

private theorem previous {s : State n} (r : Reach true s) (d : Fin n) (h : s.last = some d) :
    ∃ t : State n, legal true t (d,s.pos d) ∧ s = step t (d,s.pos d) := by
  cases r with
  | initial => contradiction
  | @play t a _ u =>
    change some a.1 = some d at h
    obtain rfl := Option.some.inj h
    have e : (step t a).pos a.1 = a.2 := by simp [step,put]
    rw [e]
    exact ⟨t,u,rfl⟩

/-- Every return is a fresh move of disk 5, with the first four on the third peg. -/
theorem return_shape (hn : 5 < n) {s : State n} {a : Move n}
    (r : Reach true s) (sep : ¬ aligned s.pos) (l : legal true s a)
    (ret : aligned (step s a).pos) :
    a.1.val = 4 ∧ s.last ≠ some a.1 ∧ s.pos a.1 ≠ a.2 ∧
    (step s a).before = [s.pos] ∧
    ∃ z : Peg, z ≠ s.pos a.1 ∧ z ≠ a.2 ∧
      ∀ i : Fin n, i.val < 4 → (step s a).pos i = z := by
  have fit := l.2.1.1
  have diff : s.pos a.1 ≠ a.2 := fit.1
  have big : 4 ≤ a.1.val := by
    apply Classical.byContradiction
    intro h
    apply sep
    intro i j hi hj
    have e := ret i j hi hj
    have ni : i ≠ a.1 := by omega
    have nj : j ≠ a.1 := by omega
    simpa [step,put,ni,nj] using e
  have d : a.1.val = 4 := by
    apply Classical.byContradiction
    intro k
    let f : Fin n := ⟨4,by omega⟩
    have lt : f < a.1 := by change 4 < a.1.val; omega
    apply (fit.2 f lt).2
    simpa [step,put,(show _ ≠ a.1 from Fin.ne_of_lt lt)] using ret f a.1 (by exact Nat.le_refl 4) big
  let first : Fin n := ⟨0,by omega⟩
  have lt : first < a.1 := by change 0 < a.1.val; omega
  obtain ⟨fs,ft⟩ := fit.2 first lt
  have fresh : s.last ≠ some a.1 := by
    intro e
    obtain ⟨t,prev,eq⟩ := previous r a.1 e
    have eq0 : s.pos first = t.pos first := by
      have m := congrArg (fun w : State n => w.pos first) eq
      simpa [step,put,(show _ ≠ a.1 from Fin.ne_of_lt lt)] using m
    have p := prev.2.1.1
    have src : t.pos a.1 = a.2 :=
      unique_other (s.pos a.1) (s.pos first) (t.pos a.1) a.2 fs.symm p.1
        (fun u => (p.2 first lt).1 (eq0.symm.trans u.symm)) diff.symm ft.symm
    apply (l.2.1.2 e).2
    have same : put s.pos a = t.pos := by
      funext i
      by_cases u : i = a.1
      · simp [put,u,src]
      · have m := congrArg (fun w : State n => w.pos i) eq
        simpa [step,put,u] using m
    rw [same]
    have h := congrArg (fun w : State n => w.before) eq
    rw [show s.before = _ from h]
    exact List.mem_cons_self
  refine ⟨d,fresh,diff,by simp [step,fresh],s.pos first,fs,ft,?_⟩
  intro i hi
  have u : i < a.1 := by omega
  simpa [step,put,(show _ ≠ a.1 from Fin.ne_of_lt u)] using
    unique_other _ _ _ _ diff (fit.2 i u).1 (fit.2 i u).2 fs ft

end EC5
