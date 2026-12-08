module

public import Petersen016.Proof.Physical

@[expose] public section

namespace PetersenGap

private def bipartiteWord (i : ℕ) : Col :=
  (0, ⟨i%2, by omega⟩)

private theorem bipartite_word {n k : ℕ} (hn : Even n) (hk : Odd k) :
    GoodWord n k bipartiteWord := by
  intro i
  have hd : 2 ∣ n := even_iff_two_dvd.mp hn
  obtain ⟨t, ht⟩ := hk
  have parity (j : ℕ) : j%n%2 = j%2 := Nat.mod_mod_of_dvd _ hd
  simp only [goodAt, outer, inner, bipartiteWord, Fin.val_zero,
    gap, Nat.zero_max, Nat.max_zero, Nat.zero_min, Nat.min_zero, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero, parity]
  omega

private theorem has_no_at_most_one {n k q : ℕ} (hq : q ≤ 1) :
    ¬ HasGapLabeling (petersen n k) q := by
  rintro ⟨l, ranges, hrange, hproper⟩
  have hzero (v : Vertex n) : ranges v = 0 := by
    obtain ⟨x,y,_,_,he⟩ := (hrange v).1
    change ranges v = (l x).val - (l y).val at he
    have hx := (l x).isLt
    omega
  have hspoke : (petersen n k).Adj ((0 : ZMod n), false) (0, true) := by
    rfl
  exact hproper _ _ hspoke ((hzero _).trans (hzero _).symm)

theorem bipartite_exact {n k : ℕ} (hk : 0 < k) (hlt : 2*k < n)
    (hn : Even n) (hodd : Odd k) :
    IsLeast {q | HasGapLabeling (petersen n k) q} 2 := by
  have hw := bipartite_word hn hodd
  have hb (v : Vertex n) : wordLabel bipartiteWord v < 2 := by
    simp only [wordLabel, bipartiteWord, Fin.val_zero]
    split <;> omega
  refine ⟨⟨fun v => ⟨wordLabel bipartiteWord v, hb v⟩, goodWord_admissible hk hlt hw⟩, ?_⟩
  intro q hq
  by_contra! h
  exact has_no_at_most_one (by omega) hq

private def knownStep {n : ℕ} (k : ℕ) (b : Bool) : ZMod n :=
  if b then k else 1

private theorem known_adj {n k : ℕ} (hk : 0 < k) (hlt : 2*k < n)
    (i : ZMod n) (b : Bool) (v : Vertex n) :
    (petersen n k).Adj (i,b) v ↔
      v = (i-knownStep k b,b) ∨ v = (i+knownStep k b,b) ∨ v = (i,!b) := by
  have nz (j : ℕ) (h0 : 0 < j) (hj : j < n) : (j : ZMod n) ≠ 0 := by
    intro he
    exact (Nat.not_le_of_gt hj) (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff j n).mp he))
  rcases v with ⟨x,c⟩
  have step_ne : (knownStep k b : ZMod n) ≠ 0 := by
    cases b
    · simpa [knownStep] using nz 1 (by omega) (by omega)
    · simpa [knownStep] using nz k hk (by omega)
  by_cases hbc : b = c
  · subst c
    change (if b = b then i ≠ x ∧ (x = i-knownStep k b ∨ x = i+knownStep k b)
       else x = i) ↔ _
    simp only [ite_true, Prod.mk.injEq, and_true]
    have hnot : b ≠ !b := by cases b <;> decide
    simp only [hnot, and_false, or_false]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      intro hi
      subst x
      rcases h with hs | hs
      · exact step_ne (sub_eq_self.mp hs.symm)
      · exact step_ne (by linear_combination hs.symm)
  · change (if b = c then i ≠ x ∧ (x = i-knownStep k b ∨ x = i+knownStep k b)
       else x = i) ↔ _
    cases b <;> cases c <;> simp_all

private abbrev Columns (n q : ℕ) := ZMod n → Fin q × Fin q

private def outGap {n q : ℕ} (c : Columns n q) (i : ZMod n) : ℕ :=
  gap (c (i-1)).1.val (c (i+1)).1.val (c i).2.val

private def inGap {n q : ℕ} (k : ℕ) (c : Columns n q) (i : ZMod n) : ℕ :=
  gap (c (i-k)).2.val (c (i+k)).2.val (c i).1.val

private def Check {n q : ℕ} (k : ℕ) (c : Columns n q) : Prop :=
  ∀ i, outGap c i ≠ outGap c (i+1) ∧ outGap c i ≠ inGap k c i ∧
    inGap k c i ≠ inGap k c (i+k)

private instance {n q : ℕ} [NeZero n] (k : ℕ) (c : Columns n q) : Decidable (Check k c) := by
  unfold Check
  infer_instance

private def labelCols {n q : ℕ} (c : Columns n q) (v : Vertex n) : Fin q :=
  if v.2 then (c v.1).2 else (c v.1).1

private theorem check_admissible {n k q : ℕ} (hk : 0 < k) (hlt : 2*k < n)
    (c : Columns n q) : Check k c ↔
    Admissible (petersen n k) (fun v => (labelCols c v).val) := by
  let d (v : Vertex n) := if v.2 then inGap k c v.1 else outGap c v.1
  have canonical (v : Vertex n) :
      RangeOn (petersen n k) (fun w => (labelCols c w).val) v (d v) := by
    rcases v with ⟨i,b⟩
    let a : Vertex n := (i-knownStep k b,b)
    let v' : Vertex n := (i+knownStep k b,b)
    let w : Vertex n := (i,!b)
    let l (x : Vertex n) := (labelCols c x).val
    have hgap : d (i,b) = gap (l a) (l v') (l w) := by cases b <;> rfl
    rw [hgap]
    have hx : ∀ x, (petersen n k).Adj (i,b) x ↔ x = a ∨ x = v' ∨ x = w := known_adj hk hlt i b
    have hd (x y : Vertex n) (h₁ : (petersen n k).Adj (i,b) x)
        (h₂ : (petersen n k).Adj (i,b) y) : l x - l y ≤ gap (l a) (l v') (l w) := by
      rcases (hx x).1 h₁ with rfl | rfl | rfl <;>
        rcases (hx y).1 h₂ with rfl | rfl | rfl <;> unfold gap <;> omega
    refine ⟨?_, hd⟩
    have hi : max (l a) (max (l v') (l w)) = l a ∨
        max (l a) (max (l v') (l w)) = l v' ∨ max (l a) (max (l v') (l w)) = l w := by omega
    have lo : min (l a) (min (l v') (l w)) = l a ∨
        min (l a) (min (l v') (l w)) = l v' ∨ min (l a) (min (l v') (l w)) = l w := by omega
    have ha := (hx a).2 (Or.inl rfl)
    have hv := (hx v').2 (Or.inr (Or.inl rfl))
    have hw := (hx w).2 (Or.inr (Or.inr rfl))
    have eh : ∃ x, (petersen n k).Adj (i,b) x ∧
        max (l a) (max (l v') (l w)) = l x := by
      rcases hi with hi | hi | hi
      · exact ⟨a,ha,hi⟩
      · exact ⟨v',hv,hi⟩
      · exact ⟨w,hw,hi⟩
    have el : ∃ x, (petersen n k).Adj (i,b) x ∧
        min (l a) (min (l v') (l w)) = l x := by
      rcases lo with lo | lo | lo
      · exact ⟨a,ha,lo⟩
      · exact ⟨v',hv,lo⟩
      · exact ⟨w,hw,lo⟩
    obtain ⟨x,hx,eh⟩ := eh
    obtain ⟨y,hy,el⟩ := el
    refine ⟨x,y,hx,hy,?_⟩
    change gap (l a) (l v') (l w) = l x - l y
    unfold gap
    rw [eh,el]
  have trip (i : ZMod n) : (petersen n k).Adj (i,false) (i+1,false) ∧
      (petersen n k).Adj (i,false) (i,true) ∧ (petersen n k).Adj (i,true) (i+k,true) :=
    ⟨(known_adj hk hlt i false _).2 (Or.inr (Or.inl rfl)),
     (known_adj hk hlt i false _).2 (Or.inr (Or.inr rfl)),
     (known_adj hk hlt i true _).2 (Or.inr (Or.inl rfl))⟩
  constructor
  · intro H
    refine ⟨d, canonical, ?_⟩
    rintro ⟨i,b⟩ v hv
    rcases (known_adj hk hlt i b v).1 hv with rfl | rfl | rfl
    · cases b
      · simpa [d, knownStep] using (H (i-1)).1.symm
      · simpa [d, knownStep] using (H (i-k)).2.2.symm
    · cases b
      · exact (H i).1
      · exact (H i).2.2
    · cases b
      · exact (H i).2.1
      · exact (H i).2.1.symm
  · rintro ⟨r, hr, hneq⟩ i
    have eq (v : Vertex n) : r v = d v := by
      obtain ⟨⟨x,y,hx,hy,he⟩,_⟩ := hr v
      obtain ⟨⟨a,b,ha,hb,hf⟩,_⟩ := canonical v
      have hxu := (canonical v).2 x y hx hy
      have hau := (hr v).2 a b ha hb
      omega
    rcases trip i with ⟨h₁,h₂,h₃⟩
    exact ⟨by simpa [eq,d] using hneq _ _ h₁,
      by simpa [eq,d] using hneq _ _ h₂,
      by simpa [eq,d] using hneq _ _ h₃⟩

private abbrev Triple := Col × Col × Col

private def threeCols (t : Triple) : Columns 3 3 := fun i =>
  ![t.1, t.2.1, t.2.2] ⟨i.val, ZMod.val_lt i⟩

private def sixCols (e o : Triple) : Columns 6 3 := fun i =>
  ![e.1, o.1, e.2.1, o.2.1, e.2.2, o.2.2] ⟨i.val, ZMod.val_lt i⟩

private def triangleGood (t : Triple) : Prop :=
  let (a,b,c) := t
  let g₀ := gap c.2.val b.2.val a.1.val
  let g₁ := gap a.2.val c.2.val b.1.val
  let g₂ := gap b.2.val a.2.val c.1.val
  g₀ ≠ g₁ ∧ g₁ ≠ g₂ ∧ g₂ ≠ g₀

private instance (t : Triple) : Decidable (triangleGood t) := by
  rcases t with ⟨a,b,c⟩
  unfold triangleGood
  infer_instance

private abbrev GoodTriangle := {t : Triple // triangleGood t}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked_three : ∀ t : Triple, ¬ Check 1 (threeCols t) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked_six : ∀ e o : GoodTriangle, ¬ Check 2 (sixCols e.val o.val) := by
  decide +kernel

private theorem no_three_at_3 : ¬ HasGapLabeling (petersen 3 1) 3 := by
  rintro ⟨l,hl⟩
  let c : Columns 3 3 := fun i => (l (i,false), l (i,true))
  have he : labelCols c = l := by
    funext v
    rcases v with ⟨i,b⟩
    cases b <;> rfl
  have h := (check_admissible (by decide : 0 < 1) (by decide : 2*1 < 3) c).2 (he.symm ▸ hl)
  let t : Triple := (c 0, c 1, c 2)
  have ht : threeCols t = c := by
    funext i
    have hcases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide +kernel
    rcases hcases i with rfl | rfl | rfl <;> rfl
  exact checked_three t (ht.symm ▸ h)

private theorem no_three_at_6 : ¬ HasGapLabeling (petersen 6 2) 3 := by
  rintro ⟨l,hl⟩
  let c : Columns 6 3 := fun i => (l (i,false), l (i,true))
  have he : labelCols c = l := by
    funext v
    rcases v with ⟨i,b⟩
    cases b <;> rfl
  have h := (check_admissible (by decide : 0 < 2) (by decide : 2*2 < 6) c).2 (he.symm ▸ hl)
  let e : Triple := (c 0, c 2, c 4)
  let o : Triple := (c 1, c 3, c 5)
  have hev : triangleGood e := ⟨(h 0).2.2, (h 2).2.2, (h 4).2.2⟩
  have hod : triangleGood o := ⟨(h 1).2.2, (h 3).2.2, (h 5).2.2⟩
  have ht : sixCols e o = c := by
    funext i
    have hcases : ∀ x : ZMod 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
      decide +kernel
    rcases hcases i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact checked_six ⟨e,hev⟩ ⟨o,hod⟩ (ht.symm ▸ h)

private def four3 : Columns 3 4 := fun i =>
  ![(0,1), (0,3), (1,0)] ⟨i.val, ZMod.val_lt i⟩

private def four6 : Columns 6 4 := fun i =>
  ![(0,3), (0,0), (0,1), (0,2), (1,0), (3,0)] ⟨i.val, ZMod.val_lt i⟩

private theorem exact_four_of_no_three {n k : ℕ} (h₄ : HasGapLabeling (petersen n k) 4)
    (h₃ : ¬ HasGapLabeling (petersen n k) 3) :
    IsLeast {q | HasGapLabeling (petersen n k) q} 4 := by
  refine ⟨h₄, ?_⟩
  rintro q ⟨l,hl⟩
  by_contra! h
  exact h₃ ⟨fun v => ⟨(l v).val, by have := (l v).isLt; omega⟩, hl⟩

theorem exception_three_one_exact :
    IsLeast {q | HasGapLabeling (petersen 3 1) q} 4 := by
  refine exact_four_of_no_three ⟨labelCols four3, ?_⟩ no_three_at_3
  exact (check_admissible (by decide) (by decide) four3).mp (by decide +kernel)

theorem exception_six_two_exact :
    IsLeast {q | HasGapLabeling (petersen 6 2) q} 4 := by
  refine exact_four_of_no_three ⟨labelCols four6, ?_⟩ no_three_at_6
  exact (check_admissible (by decide) (by decide) four6).mp (by decide +kernel)

end PetersenGap


