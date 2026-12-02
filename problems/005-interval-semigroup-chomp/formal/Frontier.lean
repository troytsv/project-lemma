import Chomp

namespace IntervalChomp.Periodic

def Gap (a k d : ℕ) : Prop :=
  0 < d ∧ ¬ Generated a k d

def board (a k x : ℕ) (C : Set ℕ) : Set ℕ :=
  {z ∈ Available a k | z < x ∨ ∃ d ∈ C, z = x + d}

def suffix (a k x y : ℕ) (C : Set ℕ) : Set ℕ :=
  {d | Gap a k d ∧ min x y + d ∈ move a k (board a k x C) y}

theorem far_move {a k x y g : ℕ} {C : Set ℕ}
    (hgen : ∀ d, g < d → Generated a k d) (hfar : y + g < x) :
    move a k (board a k x C) y = move a k (Available a k) y := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1.1, hz.2⟩
  · intro hz
    have hx : z < x := by
      by_contra! hn
      exact hz.2 ⟨by omega, hgen (z-y) (by omega)⟩
    exact ⟨⟨hz.1, Or.inl hx⟩, hz.2⟩

theorem move_board {a k x y : ℕ} {C : Set ℕ} (hC : ∀ d ∈ C, Gap a k d) :
    move a k (board a k x C) y = board a k (min x y) (suffix a k x y C) := by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1.1, ?_⟩
    by_cases hlo : z < min x y
    · exact Or.inl hlo
    · apply Or.inr
      have hz' : min x y + (z - min x y) = z := by omega
      refine ⟨z - min x y, ⟨?_, by rw [hz']; exact hz⟩, hz'.symm⟩
      by_cases hxy : x ≤ y
      · rw [Nat.min_eq_left hxy]
        rcases hz.1.2 with hd | ⟨d,hd,hde⟩
        · omega
        · have hdz : z - x = d := by omega
          rw [hdz]
          exact hC d hd
      · rw [Nat.min_eq_right (by omega)]
        have hle : y ≤ z := by omega
        have hng : ¬ Generated a k (z-y) := fun h => hz.2 ⟨hle,h⟩
        refine ⟨?_,hng⟩
        by_contra! hn
        have he : z-y = 0 := by omega
        exact hng (he.symm ▸ Generated.zero)
  · intro hz
    rcases hz.2 with hlo | ⟨d, hd, rfl⟩
    · exact ⟨⟨hz.1, Or.inl (by omega)⟩, fun hc => by omega⟩
    · exact hd.2

private theorem board_shift {a k x z t g : ℕ} {C : Set ℕ}
    (hgen : ∀ d, g < d → Generated a k d) (hz : g < z) :
    z ∈ board a k x C ↔ z+t ∈ board a k (x+t) C := by
  have av1 : z ∈ Available a k := ⟨by omega,hgen z hz⟩
  have av2 : z+t ∈ Available a k := ⟨by omega,hgen (z+t) (by omega)⟩
  constructor
  · intro h
    refine ⟨av2, ?_⟩
    rcases h.2 with hh | ⟨d,hd,he⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨d,hd,by omega⟩
  · intro h
    refine ⟨av1, ?_⟩
    rcases h.2 with hh | ⟨d,hd,he⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨d,hd,by omega⟩

theorem local_legal_shift {a k x y t g : ℕ} {C : Set ℕ}
    (hgen : ∀ d, g < d → Generated a k d) (hy : g < y) :
    y ∈ board a k x C ↔ y+t ∈ board a k (x+t) C :=
  board_shift hgen hy

theorem suffix_shift {a k x y t g : ℕ} {C : Set ℕ}
    (hgen : ∀ d, g < d → Generated a k d) (hx : g < x) (hy : g < y) :
    suffix a k x y C = suffix a k (x+t) (y+t) C := by
  ext d
  have hb : min (x+t) (y+t) = min x y + t := by omega
  have hbd : g < min x y + d := by omega
  let z := min x y + d
  have hsh : z ∈ board a k x C ↔ z+t ∈ board a k (x+t) C :=
    board_shift hgen hbd
  change (Gap a k d ∧ z ∈ move a k (board a k x C) y) ↔
    (Gap a k d ∧ min (x+t) (y+t) + d ∈ move a k (board a k (x+t) C) (y+t))
  have he : min (x+t) (y+t)+d = z+t := by dsimp [z]; omega
  rw [he]
  simp only [move_mem_iff]
  have hle : y ≤ z ↔ y+t ≤ z+t := by omega
  have hsub : z+t-(y+t)=z-y := by omega
  rw [hle,hsub,hsh]

theorem no_opening_loss_of_window {α : Type} (row : ℕ → α) (complete : α → Prop)
    {l u g : ℕ} (hl : l < u)
    (hprefix : ∀ x < u+g, complete (row x))
    (hwindow : ∀ x, u ≤ x → x < u+g → row (x-(u-l)) = row x)
    (hstep : ∀ x, u+g ≤ x → (∀ y < x, complete (row y)) →
      (∀ y, x-g ≤ y → y < x → row (y-(u-l)) = row y) →
      row (x-(u-l)) = row x) :
    (∀ x, complete (row x)) ∧ (∀ x, u ≤ x → row (x-(u-l)) = row x) := by
  have h : ∀ x, complete (row x) ∧ (u ≤ x → row (x-(u-l)) = row x) := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases hsmall : x < u+g
      · exact ⟨hprefix x hsmall, fun hu => hwindow x hu hsmall⟩
      · have hxu : u+g ≤ x := by omega
        have he := hstep x hxu (fun y hy => (ih y hy).1)
          (fun y hnear hy => (ih y hy).2 (by omega))
        exact ⟨he ▸ (ih (x-(u-l)) (by omega)).1, fun _ => he⟩
  exact ⟨fun x => (h x).1, fun x hx => (h x).2 hx⟩

theorem opening_board (a k y : ℕ) :
    move a k (Available a k) y = board a k y {d | Gap a k d} := by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1, ?_⟩
    by_cases hlo : z < y
    · exact Or.inl hlo
    · have hng : ¬ Generated a k (z-y) := fun h => hz.2 ⟨by omega, h⟩
      have hd : 0 < z-y := by
        by_contra! hn
        have he : z-y = 0 := by omega
        exact hng (he.symm ▸ Generated.zero)
      exact Or.inr ⟨z-y, ⟨hd,hng⟩, by omega⟩
  · intro hz
    refine ⟨hz.1, ?_⟩
    intro hc
    rcases hz.2 with hlo | ⟨d,hd,he⟩
    · omega
    · have hde : z-y = d := by omega
      exact hd.2 (hde ▸ hc.2)

private theorem of_finset (a k : ℕ) (F : Finset ℕ) :
    Winning a k (F : Set ℕ) ↔ ¬ Losing a k (F : Set ℕ) := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    have moves (x : ℕ) (hx : x ∈ (F : Set ℕ)) :
        Winning a k (move a k (F : Set ℕ) x) ↔
          ¬ Losing a k (move a k (F : Set ℕ) x) := by
      let T := F.filter (fun y => ¬ (x ≤ y ∧ Generated a k (y-x)))
      have hsub : T ⊂ F := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro h
        have hxF : x ∈ F := hx
        have hxT : x ∈ T := h.symm ▸ hxF
        have hn := (Finset.mem_filter.mp hxT).2
        exact hn ⟨le_rfl, by simpa using (Generated.zero : Generated a k 0)⟩
      have he : (T : Set ℕ) = move a k (F : Set ℕ) x := by
        ext z
        simp [T, move]
      rw [← he]
      exact ih T hsub
    constructor
    · intro ⟨m,hm,hw⟩ hl
      cases hl with
      | step f =>
        have hh := f m hm
        cases hh with
        | choose r hr h => exact (moves m hm).mp ⟨r,hr,h⟩ hw
    · intro hn
      by_contra hw
      apply hn
      apply Losing.step
      intro m hm
      have hchild : ¬ Losing a k (move a k (F : Set ℕ) m) :=
        fun h => hw ⟨m,hm,h⟩
      obtain ⟨r,hr,h⟩ := (moves m hm).mpr hchild
      exact ReplyExists.choose r hr h

theorem winning_iff_not_losing_bounded {a k cap : ℕ} {P : Set ℕ}
    (hcap : ∀ y ∈ P, y < cap) : Winning a k P ↔ ¬ Losing a k P := by
  classical
  let F := (Finset.range cap).filter (fun y => y ∈ P)
  have hF : (F : Set ℕ) = P := by
    ext y
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hcap y h), h⟩⟩
  rw [← hF]
  exact of_finset a k F

theorem losing_available_of_all_openings {a k g : ℕ}
    (hgen : ∀ d, g < d → Generated a k d)
    (hall : ∀ y ∈ Available a k, ¬ Losing a k (board a k y {d | Gap a k d})) :
    Losing a k (Available a k) := by
  apply Losing.step
  intro y hy
  have hb : ∀ z ∈ board a k y {d | Gap a k d}, z < y+g+1 := by
    intro z hz
    rcases hz.2 with hlo | ⟨d,hd,he⟩
    · omega
    · have hle : d ≤ g := by
        by_contra! hn
        exact hd.2 (hgen d hn)
      omega
  obtain ⟨r,hr,hl⟩ := (winning_iff_not_losing_bounded hb).mpr (hall y hy)
  rw [← opening_board] at hr hl
  exact ReplyExists.choose r hr hl

private theorem losing_iff_children {a k cap : ℕ} {P : Set ℕ}
    (hcap : ∀ y ∈ P, y < cap) :
    Losing a k P ↔ ∀ m ∈ P, ¬ Losing a k (move a k P m) := by
  have children (m : ℕ) :
      Winning a k (move a k P m) ↔ ¬ Losing a k (move a k P m) :=
    winning_iff_not_losing_bounded (fun y hy => hcap y hy.1)
  constructor
  · intro h m hm
    cases h with
    | step f =>
      have hr := f m hm
      cases hr with
      | choose r h1 h2 => exact (children m).mp ⟨r,h1,h2⟩
  · intro h
    apply Losing.step
    intro m hm
    obtain ⟨r,h1,h2⟩ := (children m).mpr (h m hm)
    exact ReplyExists.choose r h1 h2

private theorem board_bound {a k x g : ℕ} {C : Set ℕ}
    (hgen : ∀ d, g < d → Generated a k d)
    (hC : ∀ d ∈ C, Gap a k d) (z : ℕ) (hz : z ∈ board a k x C) : z < x+g+1 := by
  rcases hz.2 with hz | ⟨d,hd,rfl⟩
  · omega
  · have hle : d ≤ g := by
      by_contra! hn
      exact (hC d hd).2 (hgen d hn)
    omega

private theorem suffix_smaller {a k x y : ℕ} {C : Set ℕ} (hxy : x < y)
    (hy : y ∈ board a k x C) : suffix a k x y C ⊂ C := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro d hd
    have hp := hd.2.1.2
    rw [Nat.min_eq_left (Nat.le_of_lt hxy)] at hp
    rcases hp with hlo | ⟨e,he,hdz⟩
    · omega
    · have heq : e=d := by omega
      exact heq ▸ he
  · intro heq
    obtain ⟨d, hd, hdy⟩ := hy.2.resolve_left (by omega)
    have hh : d ∈ suffix a k x y C := heq.symm ▸ hd
    have hbad := hh.2.2
    rw [Nat.min_eq_left (Nat.le_of_lt hxy), ← hdy, Nat.sub_self] at hbad
    exact hbad ⟨le_rfl, Generated.zero⟩

theorem losing_row_shift {a k x t g : ℕ}
    (hgen : ∀ d, g < d → Generated a k d) (hxg : g < x-g)
    (hprev : ∀ v, x-g ≤ v → v < x → ∀ D : Set ℕ,
      (∀ d ∈ D, Gap a k d) →
      (Losing a k (board a k v D) ↔ Losing a k (board a k (v+t) D)))
    (hopen : ∀ y < x+t, y ∈ Available a k →
      ¬ Losing a k (board a k y {d | Gap a k d})) :
    ∀ C : Finset ℕ, (∀ d ∈ C, Gap a k d) →
      (Losing a k (board a k x C) ↔ Losing a k (board a k (x+t) C)) := by
  classical
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro hc
    rw [losing_iff_children (board_bound hgen hc), losing_iff_children (board_bound hgen hc)]
    have transfer (y : ℕ) (hy : y ∈ board a k x C) (hny : x-g ≤ y) :
        (Losing a k (move a k (board a k x C) y) ↔
          Losing a k (move a k (board a k (x+t) C) (y+t))) := by
      rw [move_board hc, move_board hc, ← suffix_shift hgen (by omega) (by omega)]
      have hmin : min (x+t) (y+t) = min x y + t := by omega
      rw [hmin]
      by_cases hyx : y < x
      · rw [Nat.min_eq_right (Nat.le_of_lt hyx)]
        exact hprev y hny hyx _ (fun _ hd => hd.1)
      · have hxy : x < y := by
          by_contra! he
          have hEq : y = x := by omega
          obtain ⟨d,hd,hdx⟩ := hy.2.resolve_left hyx
          have := (hc d hd).1
          omega
        let D := (Finset.range (g+1)).filter (fun d => d ∈ suffix a k x y C)
        have hD : (D : Set ℕ) = suffix a k x y C := by
          ext z
          constructor
          · intro hz
            exact (Finset.mem_filter.mp hz).2
          · intro hz
            have hle : z ≤ g := by
              by_contra! hn
              exact hz.1.2 (hgen z hn)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz⟩
        have hless : D ⊂ C := by
          rw [← Finset.coe_ssubset, hD]
          exact suffix_smaller hxy hy
        have hDC : ∀ d ∈ D, Gap a k d := fun d hd => hc d ((Finset.ssubset_iff_subset_ne.mp hless).1 hd)
        have hrec := ih D hless hDC
        rw [hD] at hrec
        simpa only [Nat.min_eq_left (Nat.le_of_lt hxy)] using hrec
    constructor
    · intro good z hz
      by_cases hfar : z+g < x+t
      · rw [far_move hgen hfar, opening_board]
        exact hopen z (by omega) hz.1
      · let y := z-t
        have he : y+t=z := by dsimp [y]; omega
        have hnear : x-g ≤ y := by dsimp [y]; omega
        have hy : y ∈ board a k x C := by
          apply (local_legal_shift hgen (show g < y by omega)).mpr
          rwa [he]
        have h := fun h => good y hy ((transfer y hy hnear).mpr h)
        simpa only [he] using h
    · intro good y hy
      by_cases hfar : y+g < x
      · rw [far_move hgen hfar, opening_board]
        exact hopen y (by omega) hy.1
      · have hnear : x-g ≤ y := by omega
        have hz : y+t ∈ board a k (x+t) C :=
          (local_legal_shift hgen (show g < y by omega)).mp hy
        exact fun h => good (y+t) hz ((transfer y hy hnear).mp h)

/-- Equality of two full windows and a checked finite prefix imply the unrestricted game result. -/
theorem losing_available_of_repeat {a k g l u : ℕ}
    (hgen : ∀ d, g < d → Generated a k d)
    (hgl : g < l) (hlu : l < u)
    (hprefix : ∀ y < u+g, y ∈ Available a k →
      ¬ Losing a k (board a k y {d | Gap a k d}))
    (hwin : ∀ n < g, ∀ C : Finset ℕ, (∀ d ∈ C, Gap a k d) →
      (Losing a k (board a k (l+n) C) ↔ Losing a k (board a k (u+n) C))) :
    Losing a k (Available a k) := by
  classical
  let R (x : ℕ) : Set (Finset ℕ) :=
    {C | x ∈ Available a k ∧ (∀ d ∈ C, Gap a k d) ∧ Losing a k (board a k x C)}
  let G : Finset ℕ := (Finset.range (g+1)).filter (Gap a k)
  have hG : (G : Set ℕ) = {d | Gap a k d} := by
    ext d
    constructor
    · intro hd
      exact (Finset.mem_filter.mp hd).2
    · intro hd
      have hle : d ≤ g := by
        by_contra! hn
        exact hd.2 (hgen d hn)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd⟩
  have hGC : ∀ d ∈ G, Gap a k d := fun d hd => (Finset.mem_filter.mp hd).2
  let OK (s : Set (Finset ℕ)) : Prop := G ∉ s
  have hOK (x : ℕ) (hx : x ∈ Available a k) :
      OK (R x) ↔ ¬ Losing a k (board a k x {d | Gap a k d}) := by
    change (¬ (x ∈ Available a k ∧ (∀ d ∈ G, Gap a k d) ∧ Losing a k (board a k x G))) ↔ _
    rw [hG]
    exact ⟨fun h hb => h ⟨hx,hGC,hb⟩, fun h hb => h hb.2.2⟩
  have gav (x : ℕ) (hx : g < x) : x ∈ Available a k := ⟨by omega,hgen x hx⟩
  have hMem {x : ℕ} (hx : g < x) {C : Finset ℕ} (hC : ∀ d ∈ C, Gap a k d) :
      C ∈ R x ↔ Losing a k (board a k x C) := by
    exact ⟨fun h => h.2.2, fun h => ⟨gav x hx,hC,h⟩⟩
  have pre : ∀ x < u+g, OK (R x) := by
    intro x hxu
    by_cases hx : x ∈ Available a k
    · exact (hOK x hx).mpr (hprefix x hxu hx)
    · exact fun h => hx h.1
  have same : ∀ x, u ≤ x → x < u+g → R (x-(u-l)) = R x := by
    intro x hux hxu
    ext C
    by_cases hC : ∀ d ∈ C, Gap a k d
    · rw [hMem (by omega) hC, hMem (by omega) hC]
      have h₁ : x-(u-l)=l+(x-u) := by omega
      have h₂ : x=u+(x-u) := by omega
      have hh := hwin (x-u) (by omega) C hC
      rwa [← h₂, ← h₁] at hh
    · exact ⟨fun h => (hC h.2.1).elim, fun h => (hC h.2.1).elim⟩
  have step : ∀ x, u+g ≤ x → (∀ y < x, OK (R y)) →
      (∀ y, x-g ≤ y → y < x → R (y-(u-l)) = R y) →
      R (x-(u-l)) = R x := by
    intro x hxu hk hnear
    let p := u-l
    let v := x-p
    have hpvx : v+p=x := by dsimp [v,p]; omega
    ext C
    by_cases hC : ∀ d ∈ C, Gap a k d
    · rw [hMem (by omega) hC, hMem (by omega) hC]
      have hprevious (z : ℕ) (hn : v-g ≤ z) (hzv : z < v)
          (D : Set ℕ) (hD : ∀ d ∈ D, Gap a k d) :
          Losing a k (board a k z D) ↔ Losing a k (board a k (z+p) D) := by
        let F := (Finset.range (g+1)).filter (fun d => d ∈ D)
        have hF : (F : Set ℕ) = D := by
          ext d
          constructor
          · intro hf
            exact (Finset.mem_filter.mp hf).2
          · intro hd
            have hle : d ≤ g := by
              by_contra! hn
              exact (hD d hd).2 (hgen d hn)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd⟩
        have hFg : ∀ d ∈ F, Gap a k d := fun d hd => hD d (hF ▸ hd)
        have he := hnear (z+p) (by dsimp [v,p] at hn ⊢; omega) (by omega)
        have he₂ : z+p-(u-l)=z := by dsimp [p]; omega
        rw [he₂] at he
        rw [← hF, ← hMem (by dsimp [v,p] at hn; omega) hFg,
          ← hMem (by dsimp [v,p] at hn ⊢; omega) hFg, he]
      have hopen : ∀ y < v+p, y ∈ Available a k →
          ¬ Losing a k (board a k y {d | Gap a k d}) := by
        intro y hy hyv
        exact (hOK y hyv).mp (hk y (by omega))
      have hh := losing_row_shift hgen (show g < v-g by dsimp [v,p]; omega)
        hprevious hopen C hC
      simpa only [hpvx] using hh
    · exact ⟨fun h => (hC h.2.1).elim, fun h => (hC h.2.1).elim⟩
  have all := (no_opening_loss_of_window R OK hlu pre same step).1
  exact losing_available_of_all_openings hgen (fun y hy => (hOK y hy).mp (all y))

end IntervalChomp.Periodic
