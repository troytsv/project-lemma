module

public import Petersen016.Proof.Window
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace PetersenGap

abbrev Vertex (n : ℕ) := ZMod n × Bool

def offset {n : ℕ} (k : ℕ) (layer : Bool) : ZMod n :=
  if layer then k else 1

def adjacent {n : ℕ} (k : ℕ) (v u : Vertex n) : Prop :=
  if v.2 = u.2 then
    v.1 ≠ u.1 ∧ (u.1 = v.1 - offset k v.2 ∨ u.1 = v.1 + offset k v.2)
  else u.1 = v.1

/-- The outer cycle, spokes and inner steps of the generalized Petersen graph. -/
def petersen (n k : ℕ) : SimpleGraph (Vertex n) where
  Adj := adjacent k
  symm := by
    constructor
    intro v u h
    unfold adjacent at *
    by_cases he : v.2 = u.2
    · simp only [he, ite_true] at h
      simp only [ite_true, he]
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with hu | hu
      · right
        rw [hu]
        abel
      · left
        rw [hu]
        abel
    · simp only [he, ite_false] at h
      simp only [Ne.symm he, ite_false]
      exact h.symm
  loopless := by
    constructor
    intro v
    simp [adjacent]

/-- A range is attained by an ordered pair of neighbors and bounds every such
difference. This expresses maximum minus minimum without a finiteness instance. -/
def RangeOn {V : Type*} (G : SimpleGraph V) (label : V → ℕ) (v : V) (d : ℕ) : Prop :=
  (∃ x y, G.Adj v x ∧ G.Adj v y ∧ d = label x - label y) ∧
  ∀ x y, G.Adj v x → G.Adj v y → label x - label y ≤ d

def Admissible {V : Type*} (G : SimpleGraph V) (label : V → ℕ) : Prop :=
  ∃ ranges : V → ℕ, (∀ v, RangeOn G label v (ranges v)) ∧
    ∀ u v, G.Adj u v → ranges u ≠ ranges v

private def before {n : ℕ} (k : ℕ) (v : Vertex n) : Vertex n := (v.1 - offset k v.2,v.2)
private def after {n : ℕ} (k : ℕ) (v : Vertex n) : Vertex n := (v.1 + offset k v.2,v.2)
private def across {n : ℕ} (v : Vertex n) : Vertex n := (v.1,!v.2)

private theorem offset_ne_zero {n k : ℕ} (hk : 0 < k) (hn : 2*k < n) (b : Bool) :
    (offset k b : ZMod n) ≠ 0 := by
  have hr {x : ℕ} (hx : 0 < x) (hxn : x < n) : (x : ZMod n) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hxn, Nat.ne_of_gt hx] at hh
  cases b
  · simpa [offset] using hr (by omega : 0 < 1) (by omega)
  · simpa [offset] using hr hk (by omega)

private theorem adj_iff {n k : ℕ} (hk : 0 < k) (hn : 2*k < n) (v u : Vertex n) :
    (petersen n k).Adj v u ↔ u = before k v ∨ u = after k v ∨ u = across v := by
  change adjacent k v u ↔ _
  unfold adjacent
  by_cases he : v.2 = u.2
  · simp only [he, ite_true]
    have hcross : u ≠ across v := by
      intro h
      have h' := congrArg Prod.snd h
      change u.2 = !v.2 at h'
      rw [← he] at h'
      cases v.2 <;> simp at h'
    have ha : v.1 ≠ v.1 - offset k v.2 := by
      intro h
      apply offset_ne_zero hk hn v.2
      exact (sub_eq_self.mp h.symm)
    have hb : v.1 ≠ v.1 + offset k v.2 := by
      intro h
      apply offset_ne_zero hk hn v.2
      linear_combination h.symm
    simp only [hcross, or_false, before, after, Prod.ext_iff, ← he, and_true]
    exact ⟨And.right, fun h => ⟨by rcases h with h | h <;> rwa [h], h⟩⟩
  · simp only [he, ite_false]
    have hb : u.2 = !v.2 := by
      cases hv : v.2 <;> cases hu : u.2 <;> simp_all
    simp [before, after, across, Prod.ext_iff, hb]

private theorem range_of_three {V : Type*} (G : SimpleGraph V) (label : V → ℕ)
    (v a b c : V) (h : ∀ x, G.Adj v x ↔ x = a ∨ x = b ∨ x = c) :
    RangeOn G label v (gap (label a) (label b) (label c)) := by
  let hi := max (label a) (max (label b) (label c))
  let lo := min (label a) (min (label b) (label c))
  have hhi : ∃ x, G.Adj v x ∧ hi = label x := by
    have hm : hi = label a ∨ hi = label b ∨ hi = label c := by dsimp [hi]; omega
    rcases hm with hm | hm | hm
    · exact ⟨a,(h a).2 (Or.inl rfl),hm⟩
    · exact ⟨b,(h b).2 (Or.inr (Or.inl rfl)),hm⟩
    · exact ⟨c,(h c).2 (Or.inr (Or.inr rfl)),hm⟩
  have hlo : ∃ x, G.Adj v x ∧ lo = label x := by
    have hm : lo = label a ∨ lo = label b ∨ lo = label c := by dsimp [lo]; omega
    rcases hm with hm | hm | hm
    · exact ⟨a,(h a).2 (Or.inl rfl),hm⟩
    · exact ⟨b,(h b).2 (Or.inr (Or.inl rfl)),hm⟩
    · exact ⟨c,(h c).2 (Or.inr (Or.inr rfl)),hm⟩
  obtain ⟨x,hx,ex⟩ := hhi
  obtain ⟨y,hy,ey⟩ := hlo
  refine ⟨⟨x,y,hx,hy,?_⟩,?_⟩
  · change hi - lo = label x - label y
    rw [ex,ey]
  · intro u w hu hw
    rcases (h u).1 hu with rfl | rfl | rfl <;>
      rcases (h w).1 hw with rfl | rfl | rfl <;> unfold gap <;> omega

def wordLabel {n : ℕ} (w : ℕ → Col) (v : Vertex n) : ℕ :=
  if v.2 then (w v.1.val).2.val else (w v.1.val).1.val

private def wordRange {n : ℕ} (k : ℕ) (w : ℕ → Col) (v : Vertex n) : ℕ :=
  gap (wordLabel w (before k v)) (wordLabel w (after k v)) (wordLabel w (across v))

private theorem window_outer {n k : ℕ} [NeZero n] (w : ℕ → Col) (x : ZMod n)
    {t : ℕ} (ht : 1 ≤ t) :
    outer (fun j => w ((x.val+j)%n)) t = wordRange k w (x+(t : ZMod n),false) := by
  have hv (j : ℕ) : (x.val+j)%n = (x+(j : ZMod n)).val := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have hsub : x + ((t-1 : ℕ) : ZMod n) = x+(t : ZMod n)-1 := by
    rw [Nat.cast_sub ht, Nat.cast_one]
    abel
  simp [outer, wordRange, wordLabel, before, after, across, offset, hv, hsub, add_assoc]

private theorem window_inner {n k : ℕ} [NeZero n] (w : ℕ → Col) (x : ZMod n)
    {t : ℕ} (ht : k ≤ t) :
    inner k (fun j => w ((x.val+j)%n)) t = wordRange k w (x+(t : ZMod n),true) := by
  have hv (j : ℕ) : (x.val+j)%n = (x+(j : ZMod n)).val := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have hsub : x + ((t-k : ℕ) : ZMod n) = x+(t : ZMod n)-k := by
    rw [Nat.cast_sub ht]
    abel
  simp [inner, wordRange, wordLabel, before, after, across, offset, hv, hsub, add_assoc]

theorem goodWord_admissible {n k : ℕ} (hk : 0 < k) (hn : 2*k < n) {w : ℕ → Col}
    (hw : GoodWord n k w) : Admissible (petersen n k) (wordLabel w) := by
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨wordRange k w, fun v => range_of_three _ _ v _ _ _ (adj_iff hk hn v), ?_⟩
  have gaps (i : ZMod n) :
      wordRange k w (i,false) ≠ wordRange k w (i+1,false) ∧
      wordRange k w (i,false) ≠ wordRange k w (i,true) ∧
      wordRange k w (i,true) ≠ wordRange k w (i+(k : ZMod n),true) := by
    let x := i - (k : ZMod n)
    have h := hw ⟨x.val,ZMod.val_lt x⟩
    change goodAt k (fun t => w ((x.val+t)%n)) at h
    unfold goodAt at h
    rw [window_outer (k := k) w x (by omega : 1 ≤ k),
      window_outer (k := k) w x (by omega : 1 ≤ k+1),
      window_inner w x (by omega : k ≤ k),
      window_inner w x (by omega : k ≤ k+k)] at h
    have hx : x+(k : ZMod n) = i := sub_add_cancel _ _
    have h1 : x+((k+1 : ℕ) : ZMod n) = i+1 := by rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hx]
    have h2 : x+((k+k : ℕ) : ZMod n) = i+k := by rw [Nat.cast_add, ← add_assoc, hx]
    simpa only [hx,h1,h2] using h
  rintro ⟨i,b⟩ v h
  rcases (adj_iff hk hn (i,b) v).1 h with rfl | rfl | rfl
  · cases b
    · simpa [before, offset] using (gaps (i - 1)).1.symm
    · simpa [before, offset] using (gaps (i - (k : ZMod n))).2.2.symm
  · cases b
    · exact (gaps i).1
    · exact (gaps i).2.2
  · cases b
    · exact (gaps i).2.1
    · exact (gaps i).2.1.symm

theorem wordLabel_lt {n : ℕ} (w : ℕ → Col) (v : Vertex n) : wordLabel w v < 3 := by
  unfold wordLabel
  split
  · exact (w v.1.val).2.isLt
  · exact (w v.1.val).1.isLt

theorem odd_no_two_labels {n k : ℕ} (hk : 0 < k) (hn : 2*k < n) (ho : Odd n) :
    ¬ ∃ l : Vertex n → Fin 2, Admissible (petersen n k) (fun v => (l v).val) := by
  rintro ⟨l, range, hrange, hproper⟩
  let g (j : ℕ) := range ((j : ZMod n),false)
  have bounded (j : ℕ) : g j ≤ 1 := by
    obtain ⟨x,y,_,_,he⟩ := (hrange ((j : ZMod n),false)).1
    change g j = (l x).val - (l y).val at he
    have hx := (l x).isLt
    omega
  have diff (j : ℕ) : g j ≠ g (j+1) := by
    have hedge := (adj_iff hk hn ((j : ZMod n),false) (after k ((j : ZMod n),false))).2
      (Or.inr (Or.inl rfl))
    simpa [g, after, offset, Nat.cast_add] using hproper _ _ hedge
  have flip (j : ℕ) : g (j+1) = 1-g j := by
    have := bounded j
    have := bounded (j+1)
    have := diff j
    omega
  have altGap (j : ℕ) : g j = if j%2=0 then g 0 else 1-g 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [flip, ih]
      have := bounded 0
      split <;> split <;> omega
  obtain ⟨s,hs⟩ := ho
  have hend : g (n-1) = g 0 := by
    rw [altGap]
    have he : (n-1)%2 = 0 := by omega
    simp [he]
  have hzero : g n = g 0 := by simp [g]
  have h := diff (n-1)
  have hadd : n-1+1 = n := by omega
  rw [hadd,hend,hzero] at h
  exact h rfl


/-- A neighborhood-range coloring using labels 0 through q-1. -/
def HasGapLabeling {V : Type*} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ l : V → Fin q, Admissible G (fun v => (l v).val)

theorem goodWord_hasThree {n k : ℕ} (hk : 0 < k) (hn : 2*k < n) {w : ℕ → Col}
    (hw : GoodWord n k w) : HasGapLabeling (petersen n k) 3 :=
  ⟨fun v => ⟨wordLabel w v, wordLabel_lt w v⟩, goodWord_admissible hk hn hw⟩

theorem odd_no_atMost_two {n k q : ℕ} (hk : 0 < k) (hn : 2*k < n) (ho : Odd n)
    (hq : q ≤ 2) : ¬ HasGapLabeling (petersen n k) q := by
  rintro ⟨l, h⟩
  exact odd_no_two_labels hk hn ho ⟨fun v => ⟨(l v).val, lt_of_lt_of_le (l v).isLt hq⟩, h⟩

theorem exact_of_goodWord {n k : ℕ} (hk : 0 < k) (hn : 2*k < n) (ho : Odd n)
    {w : ℕ → Col} (hw : GoodWord n k w) :
    IsLeast {q | HasGapLabeling (petersen n k) q} 3 := by
  refine ⟨goodWord_hasThree hk hn hw, ?_⟩
  intro q hq
  by_contra! hlt
  exact odd_no_atMost_two hk hn ho (by omega : q ≤ 2) hq

end PetersenGap
