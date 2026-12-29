import Landing
namespace EC5.Sample
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def fromDigits (a b c d e : Peg) (last : Fin 5) (before : Nat) : View 5 :=
  ⟨fun i => if i.val = 0 then a else if i.val = 1 then b else
    if i.val = 2 then c else if i.val = 3 then d else e,
   some last, fun p => ((before / 2^p.val) % 2 == 1), true⟩

def v0 : View 5 := view (opening 5)
def v1 : View 5 := fromDigits 0 0 0 0 1 0 2
def v2 : View 5 := fromDigits 0 0 0 0 1 0 4
def v3 : View 5 := arrival 0 1 2
def v4 : View 5 := fromDigits 0 0 0 0 2 0 2
def v5 : View 5 := fromDigits 0 0 0 0 2 0 4
def v6 : View 5 := arrival 0 2 1
def v7 : View 5 := fromDigits 0 1 1 1 0 0 2
def v8 : View 5 := fromDigits 0 1 1 1 0 0 6
def v9 : View 5 := fromDigits 0 1 1 1 2 0 2
def v10 : View 5 := fromDigits 0 1 1 1 2 0 6
def v11 : View 5 := fromDigits 0 2 2 2 0 0 4
def v12 : View 5 := fromDigits 0 2 2 2 0 0 6
def v13 : View 5 := fromDigits 0 2 2 2 1 0 4
def v14 : View 5 := fromDigits 0 2 2 2 1 0 6
def v15 : View 5 := fromDigits 1 0 0 0 0 0 1
def v16 : View 5 := fromDigits 1 0 0 0 1 0 1
def v17 : View 5 := fromDigits 1 0 0 0 1 0 5
def v18 : View 5 := fromDigits 1 0 0 0 2 0 1
def v19 : View 5 := fromDigits 1 0 0 0 2 0 5
def v20 : View 5 := fromDigits 1 1 1 1 0 0 1
def v21 : View 5 := fromDigits 1 1 1 1 0 0 4
def v22 : View 5 := arrival 1 0 2
def v23 : View 5 := fromDigits 1 1 1 1 2 0 1
def v24 : View 5 := fromDigits 1 1 1 1 2 0 4
def v25 : View 5 := arrival 1 2 0
def v26 : View 5 := fromDigits 1 2 2 2 0 0 4
def v27 : View 5 := fromDigits 1 2 2 2 0 0 5
def v28 : View 5 := fromDigits 1 2 2 2 1 0 4
def v29 : View 5 := fromDigits 1 2 2 2 1 0 5
def v30 : View 5 := fromDigits 2 0 0 0 0 0 1
def v31 : View 5 := fromDigits 2 0 0 0 1 0 1
def v32 : View 5 := fromDigits 2 0 0 0 1 0 3
def v33 : View 5 := fromDigits 2 0 0 0 2 0 1
def v34 : View 5 := fromDigits 2 0 0 0 2 0 3
def v35 : View 5 := fromDigits 2 1 1 1 0 0 2
def v36 : View 5 := fromDigits 2 1 1 1 0 0 3
def v37 : View 5 := fromDigits 2 1 1 1 2 0 2
def v38 : View 5 := fromDigits 2 1 1 1 2 0 3
def v39 : View 5 := fromDigits 2 2 2 2 0 0 1
def v40 : View 5 := fromDigits 2 2 2 2 0 0 2
def v41 : View 5 := arrival 2 0 1
def v42 : View 5 := fromDigits 2 2 2 2 1 0 1
def v43 : View 5 := fromDigits 2 2 2 2 1 0 2
def v44 : View 5 := arrival 2 1 0

def sampled : List (View 5 × List (View 5)) := [
  (v0, [v15, v30]),
  (v3, [v16, v31]),
  (v6, [v18, v33]),
  (v22, [v7, v35]),
  (v25, [v9, v37]),
  (v41, [v11, v26]),
  (v44, [v13, v28]),
  (v1, [v6, v32]),
  (v2, [v6, v17]),
  (v4, [v3, v34]),
  (v5, [v3, v19]),
  (v20, [v25, v36]),
  (v21, [v8, v25]),
  (v23, [v22, v38]),
  (v24, [v10, v22]),
  (v39, [v27, v44]),
  (v40, [v12, v44]),
  (v42, [v29, v41]),
  (v43, [v14, v41])]

theorem checked : sampled.all (fun t => row t.1 t.2) = true := by decide +kernel

theorem covers : ∀ x y z : Peg, x ≠ y → x ≠ z → y ≠ z →
    sampled.any (fun t => same t.1 (arrival x y z)) = true := by decide +kernel

theorem landing_row (x y z : Peg) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    ∃ dst, (arrival x y z,dst) ∈ sampled ∧ row (arrival x y z) dst = true := by
  obtain ⟨⟨v,dst⟩,mem,eq⟩ := List.any_eq_true.mp (covers x y z a b c)
  change same v (arrival x y z) = true at eq
  obtain rfl := (same_iff _ _).mp eq
  exact ⟨dst,mem,List.all_eq_true.mp checked _ mem⟩

theorem all_returns {n : Nat} (hn : 5 < n) {s : State n} {a : Move n}
    (r : Reach true s) (sep : ¬aligned s.pos) (l : legal true s a)
    (ret : aligned (step s a).pos) :
    ∃ dst, (project hn (view (step s a)),dst) ∈ sampled ∧
      row (project hn (view (step s a))) dst = true := by
  obtain ⟨x,y,z,i,j,k,eq⟩ := return_key hn r sep l ret
  rw [eq]
  exact landing_row x y z i j k

end EC5.Sample
