module

public import Lemma038.RecBalance
public import Lemma038.RecSeven

@[expose] public section

/-!
Walk inward from each change in the set of singly occupied b-pairs.
A singleton pays four steps, a triple pays two. A missed site gives
nine occupied pairs, eight starting at a full pair, or a progression
through the site itself. Repeated positions on short orbits are allowed.
-/
namespace AbelianFour.Stability.Recognition
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {S T : Finset G} {a b t x : G}

private lemma occupied_edge {y : G} (h : y ∈ edges S b) : Occupied S b y := by
  by_cases q : y ∈ S
  · exact .inl q
  · exact .inr (by by_contra r; exact (mem_edges.mp h) (iff_of_false q r))

private lemma end_walk (f : ℕ → G) (start : f 0 ∈ edges S b)
    (step : ∀ i : ℕ, i < 4 → f i ∈ edges S b → f (i+1) ∉ edges S b →
      2 ≤ i ∧ Occupied S b (f (i+1))) :
    (∀ i : ℕ, i ≤ 3 → Occupied S b (f i)) ∧
    (Occupied S b (f 4) ∨ f 3 ∈ S ∧ f 3+b ∈ S) := by
  have live (i : ℕ) (h : i ≤ 2) : f i ∈ edges S b := by
    induction i with
    | zero => exact start
    | succ i ih =>
      by_contra miss
      have := (step i (by omega) (ih (by omega)) miss).1
      omega
  have reach (i : ℕ) (h : i < 4) (he : f i ∈ edges S b) :
      Occupied S b (f (i+1)) := by
    by_cases e : f (i+1) ∈ edges S b
    · exact occupied_edge e
    · exact (step i h he e).2
  have third := reach 2 (by decide) (live 2 (by decide))
  constructor
  · intro i hi
    by_cases h : i = 3
    · subst i; exact third
    exact occupied_edge (live _ (by omega))
  · by_cases h : f 3 ∈ edges S b
    · exact Or.inl (reach 3 (by decide) h)
    have eq := not_not.mp (mt mem_edges.mpr h)
    exact .inr (third.elim (fun hp => ⟨hp,eq.mp hp⟩) (fun hp => ⟨eq.mpr hp,hp⟩))

omit [DecidableEq G] in
private lemma span_occ {l r : ℕ}
    (left : ∀ i : ℕ, i ≤ l → Occupied S b (x-i•a))
    (right : ∀ i : ℕ, i ≤ r → Occupied S b (x+i•a)) :
    ∀ i : ℕ, i ≤ l+r → Occupied S b (x-l•a+i•a) := by
  intro i hi
  by_cases p : i ≤ l
  · have e : l•a = (l-i)•a+i•a := by rw [← add_nsmul,Nat.sub_add_cancel p]
    rw [e, ← sub_sub, sub_add_cancel]
    exact left (l-i) (by omega)
  · have e : i•a = l•a+(i-l)•a := by rw [← add_nsmul,Nat.add_sub_of_le (by omega)]
    rw [e, ← add_assoc, sub_add_cancel]
    exact right (i-l) (by omega)

omit [DecidableEq G] in
private lemma extend_occ {f : ℕ → G} (front : ∀ i : ℕ, i ≤ 3 → Occupied S b (f i))
    (last : Occupied S b (f 4)) : ∀ i : ℕ, i ≤ 4 → Occupied S b (f i) := by
  intro i hi
  by_cases p : i = 4
  · subst i; exact last
  exact front _ (by omega)

omit [DecidableEq G] in
private lemma impossible_walk (ap : Free S)
    (long : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → d•a ≠ 0)
    (ls : ∀ i : ℕ, i ≤ 3 → Occupied S b (x-i•a))
    (rs : ∀ i : ℕ, i ≤ 3 → Occupied S b (x+i•a))
    (le : Occupied S b (x-4•a) ∨ x-3•a ∈ S ∧ x-3•a+b ∈ S)
    (re : Occupied S b (x+4•a) ∨ x+3•a ∈ S ∧ x+3•a+b ∈ S) : False := by
  rcases le with lv|lf <;> rcases re with rv|rf
  · exact nine_occupied ap long b (x-4•a)
      (span_occ (l:=4) (r:=4) (extend_occ (f:=fun i => x-i•a) ls lv)
        (extend_occ (f:=fun i => x+i•a) rs rv))
  · have flip (i : ℕ) : i•(-a) = -(i•a) := by
      induction i with
      | zero => simp
      | succ i ih => rw [succ_nsmul, succ_nsmul, ih]; abel
    have long' : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → d•(-a) ≠ 0 := by
      intro d lo hi
      rw [flip]
      exact neg_ne_zero.mpr (long d lo hi)
    have left : ∀ i : ℕ, i ≤ 3 → Occupied S b (x-i•(-a)) := by
      intro i hi
      rw [flip,sub_neg_eq_add]
      exact rs _ hi
    have right : ∀ i : ℕ, i ≤ 4 → Occupied S b (x+i•(-a)) := by
      intro i hi
      rw [flip,← sub_eq_add_neg]
      exact extend_occ (f:=fun i => x-i•a) ls lv i hi
    have eight := span_occ left right
    rw [flip, sub_neg_eq_add] at eight
    exact seven_occupied ap long' b (x+3•a) rf.1 rf.2 eight
  · exact seven_occupied ap long b (x-3•a) lf.1 lf.2
      (span_occ (l:=3) (r:=4) ls (extend_occ (f:=fun i => x+i•a) rs rv))
  · have no (u : G) (l : x-3•a+u ∈ S) (c : x+u ∈ S) (r : x+3•a+u ∈ S) : False := by
      have e := (ap _ l _ c _ r (by abel)).2
      have z : x = x+3•a := add_right_cancel e
      exact long 3 (by decide) (by decide) (add_left_cancel (z.symm.trans (add_zero _).symm))
    have middle : Occupied S b x := by simpa only [zero_nsmul, sub_zero] using ls 0 (by decide)
    rcases middle with h|h
    · exact no 0 (by rw [add_zero]; exact lf.1) (by rwa [add_zero]) (by rw [add_zero]; exact rf.1)
    · exact no b lf.2 h rf.2

theorem long_singletons (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sq : T = square t a b) (h : Four T t (t+a) (t+b) (t+a+b))
    (b0 : b ≠ 0) (long : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → d•a ≠ 0) :
    S.card ≤ 5 * (layer S T 1).card := by
  let X := edges S b
  let slot (p : G × ℕ) :=
    let y := p.1-b-a-t
    if y ∈ X then y-p.2•a else y+a+p.2•a
  apply (rows_le_edges ap b0).trans
  apply le_trans _ (place_card ap ft n)
  apply card_le_card_of_surjOn slot
  intro x hx
  change x ∈ X at hx
  by_contra miss
  have right := end_walk (S:=S) (b:=b) (fun i => x+i•a) (by simpa using hx) (by
    intro i hi live absent
    rw [succ_nsmul,← add_assoc] at absent ⊢
    have ch : x+i•a ∈ edges (edges S b) a := mem_edges.mpr (fun p => absent (p.mp live))
    by_contra bad
    apply miss
    have ok : i < 2 ∨ ¬ Occupied S b (x+i•a+a) := by
      by_cases p : i < 2
      · exact .inl p
      exact .inr (fun r => bad ⟨by omega,r⟩)
    refine ⟨(x+i•a+t+a+b,i), place_of_change sq h ch hi (ok.imp_right Or.inr),?_⟩
    change x+i•a ∈ X at live
    simp only [slot,add_sub_cancel_right,ite_eq_left live])
  have left := end_walk (S:=S) (b:=b) (fun i => x-i•a) (by simpa using hx) (by
    intro i hi live absent
    rw [succ_nsmul,← sub_sub] at absent ⊢
    have stay : x-i•a-a+a ∈ edges S b := by rwa [sub_add_cancel]
    have ch : x-i•a-a ∈ edges (edges S b) a := mem_edges.mpr (fun p => absent (p.mpr stay))
    by_contra bad
    apply miss
    have ok : i < 2 ∨ ¬ Occupied S b (x-i•a-a) := by
      by_cases p : i < 2
      · exact .inl p
      exact .inr (fun r => bad ⟨by omega,r⟩)
    refine ⟨(x-i•a-a+t+a+b,i), place_of_change sq h ch hi (ok.imp_right Or.inl),?_⟩
    change x-i•a-a ∉ X at absent
    simp only [slot,add_sub_cancel_right,ite_eq_right absent,sub_add_cancel])
  exact impossible_walk ap long left.1 right.1 left.2 right.2

end AbelianFour.Stability.Recognition
