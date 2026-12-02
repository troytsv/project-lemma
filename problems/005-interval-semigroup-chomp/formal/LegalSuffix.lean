import Frontier

namespace IntervalChomp.Periodic

theorem generated_add {a k x y : Nat} (hx : Generated a k x) (hy : Generated a k y) :
    Generated a k (x+y) := by
  induction hy with
  | zero => simpa using hx
  | @step u g hu hlow hhigh ih =>
    rw [← Nat.add_assoc]
    exact Generated.step ih hlow hhigh

def LegalBoard (a k : Nat) (P : Set Nat) : Prop :=
  ∀ ⦃z w⦄, z ∈ P → w ∈ Available a k → w ≤ z → Generated a k (z-w) → w ∈ P

theorem legal_available (a k : Nat) : LegalBoard a k (Available a k) :=
  fun _ _ _ hw _ _ => hw

theorem legal_move {a k m : Nat} {P : Set Nat} (hP : LegalBoard a k P) :
    LegalBoard a k (move a k P m) := by
  intro z w hz hw hwz hgen
  refine ⟨hP hz.1 hw hwz hgen, ?_⟩
  rintro ⟨hmw, hmwgen⟩
  apply hz.2
  refine ⟨by omega, ?_⟩
  have hd := generated_add hmwgen hgen
  rw [show w-m+(z-w)=z-m by omega] at hd
  exact hd

def LegalSuffix (a k x : Nat) (C : Set Nat) : Prop :=
  (∀ d ∈ C, Gap a k d ∧ x+d ∈ Available a k) ∧
  ∀ ⦃d e⦄, d ∈ C → Gap a k e → x+e ∈ Available a k →
    e ≤ d → Generated a k (d-e) → e ∈ C

theorem legal_board_of_suffix {a k x : Nat} {C : Set Nat}
    (hC : LegalSuffix a k x C) :
    LegalBoard a k (board a k x C) := by
  intro z w hz hw hwz hgen
  refine ⟨hw, ?_⟩
  rcases lt_or_ge w x with hwx | hxw
  · exact Or.inl hwx
  · right
    obtain ⟨d, hd, he⟩ := hz.2.resolve_left (by omega)
    let e := w-x
    have heq : x+e=w := by dsimp [e]; omega
    have hed : e ≤ d := by omega
    have hdiff : d-e=z-w := by omega
    have hePos : 0 < e := by
      by_contra! h
      have hf : d-e=d := by omega
      exact (hC.1 d hd).1.2 (by rwa [← hdiff, hf] at hgen)
    have heGap : Gap a k e := by
      refine ⟨hePos, ?_⟩
      intro hg
      have hs := generated_add hg (hdiff ▸ hgen : Generated a k (d-e))
      rw [show e+(d-e)=d by omega] at hs
      exact (hC.1 d hd).1.2 hs
    exact ⟨e, hC.2 hd heGap (heq ▸ hw) hed (by rwa [hdiff]), heq.symm⟩

theorem legal_suffix_of_move {a k x y : Nat} {C : Set Nat}
    (hC : LegalSuffix a k x C) :
    LegalSuffix a k (min x y) (suffix a k x y C) := by
  constructor
  · intro d hd
    exact ⟨hd.1, hd.2.1.1⟩
  · intro d e hd he haved hed hdiff
    refine ⟨he, ?_⟩
    apply legal_move (m:=y) (legal_board_of_suffix hC) hd.2 haved (by omega)
    rwa [show min x y+d-(min x y+e)=d-e by omega]

theorem legal_suffix_shift {a k x t g : Nat} {C : Set Nat}
    (hgen : ∀ d, g < d → Generated a k d) (hx : g < x) :
    LegalSuffix a k x C ↔ LegalSuffix a k (x+t) C := by
  have av (v d : Nat) (hv : g < v) : v+d ∈ Available a k :=
    ⟨by omega, hgen _ (by omega)⟩
  constructor
  · intro h
    exact ⟨fun d hd => ⟨(h.1 d hd).1, av _ _ (by omega)⟩,
      fun _ _ hd he _ hl hg => h.2 hd he (av x _ hx) hl hg⟩
  · intro h
    exact ⟨fun d hd => ⟨(h.1 d hd).1, av x _ hx⟩,
      fun _ _ hd he _ hl hg => h.2 hd he (av _ _ (by omega)) hl hg⟩

theorem bounded_losing_iff_children {a k cap : ℕ} {P : Set ℕ}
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

theorem legal_board_bound {a k x g : ℕ} {C : Set ℕ}
    (hgen : ∀ d, g < d → Generated a k d)
    (hC : ∀ d ∈ C, Gap a k d) (z : ℕ) (hz : z ∈ board a k x C) : z < x+g+1 := by
  rcases hz.2 with hz | ⟨d,hd,rfl⟩
  · omega
  · have hle : d ≤ g := by
      by_contra! hn
      exact (hC d hd).2 (hgen d hn)
    omega

theorem high_move_suffix_smaller {a k x y : ℕ} {C : Set ℕ} (hxy : x < y)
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

theorem losing_legal_row_shift {a k x t g : ℕ}
    (hgen : ∀ d, g < d → Generated a k d) (hxg : g < x-g)
    (hprev : ∀ v, x-g ≤ v → v < x → ∀ D : Set ℕ,
      LegalSuffix a k v D →
      (Losing a k (board a k v D) ↔ Losing a k (board a k (v+t) D)))
    (hopen : ∀ y < x+t, y ∈ Available a k →
      ¬ Losing a k (board a k y {d | Gap a k d})) :
    ∀ C : Finset ℕ, LegalSuffix a k x C →
      (Losing a k (board a k x C) ↔ Losing a k (board a k (x+t) C)) := by
  classical
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro hc
    have hcg : ∀ d ∈ C, Gap a k d := fun d hd => (hc.1 d hd).1
    rw [bounded_losing_iff_children (legal_board_bound hgen hcg), bounded_losing_iff_children (legal_board_bound hgen hcg)]
    have transfer (y : ℕ) (hy : y ∈ board a k x C) (hny : x-g ≤ y) :
        (Losing a k (move a k (board a k x C) y) ↔
          Losing a k (move a k (board a k (x+t) C) (y+t))) := by
      have hlegal := legal_suffix_of_move (y:=y) hc
      rw [move_board hcg, move_board hcg, ← suffix_shift hgen (by omega) (by omega)]
      have hmin : min (x+t) (y+t) = min x y + t := by omega
      rw [hmin]
      by_cases hyx : y < x
      · rw [Nat.min_eq_right (Nat.le_of_lt hyx)]
        rw [Nat.min_eq_right (by omega)] at hlegal
        exact hprev y hny hyx _ hlegal
      · have hxy : x < y := by
          by_contra! he
          have hEq : y = x := by omega
          obtain ⟨d,hd,hdx⟩ := hy.2.resolve_left hyx
          have := (hcg d hd).1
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
          exact high_move_suffix_smaller hxy hy
        rw [Nat.min_eq_left (by omega), ← hD] at hlegal
        have hrec := ih D hless hlegal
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
theorem losing_available_of_legal_repeat {a k g l u : ℕ}
    (hgen : ∀ d, g < d → Generated a k d)
    (hgl : g < l) (hlu : l < u)
    (hprefix : ∀ y < u+g, y ∈ Available a k →
      ¬ Losing a k (board a k y {d | Gap a k d}))
    (hwin : ∀ n < g, ∀ C : Finset ℕ, LegalSuffix a k (l+n) C →
      (Losing a k (board a k (l+n) C) ↔ Losing a k (board a k (u+n) C))) :
    Losing a k (Available a k) := by
  classical
  let R (x : ℕ) : Set (Finset ℕ) :=
    {C | x ∈ Available a k ∧ LegalSuffix a k x C ∧ Losing a k (board a k x C)}
  let G (x : Nat) : Finset Nat :=
    (Finset.range (g+1)).filter (fun d => Gap a k d ∧ x+d ∈ Available a k)
  have hG (x : Nat) (d : Nat) : d ∈ G x ↔ Gap a k d ∧ x+d ∈ Available a k := by
    simp only [G, Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun hd => ⟨?_,hd⟩⟩
    by_contra! hh
    exact hd.1.2 (hgen d (by omega))
  have hGC (x : Nat) : LegalSuffix a k x (G x) := by
    exact ⟨fun d hd => (hG x d).mp hd, fun _ e _ hgap hav _ _ => (hG x e).mpr ⟨hgap,hav⟩⟩
  have hBoard (x : Nat) : board a k x (G x) = board a k x {d | Gap a k d} := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1, hz.2.imp_right ?_⟩
      rintro ⟨d, hd, rfl⟩
      exact ⟨d, ((hG x d).mp hd).1, rfl⟩
    · intro hz
      refine ⟨hz.1, hz.2.imp_right ?_⟩
      rintro ⟨d, hd, rfl⟩
      exact ⟨d, (hG x d).mpr ⟨hd, hz.1⟩, rfl⟩
  let H : Finset Nat := (Finset.range (g+1)).filter (Gap a k)
  have hGH (x : Nat) (hx : g < x) : G x = H := by
    ext d
    rw [hG]
    simp only [H, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hd => ⟨by by_contra! hh; exact hd.1.2 (hgen d (by omega)), hd.1⟩,
      fun hd => ⟨hd.2, ⟨by omega, hgen _ (by omega)⟩⟩⟩
  let Rall (x : Nat) : Set (Finset Nat) × Prop := (R x, G x ∉ R x)
  let OK (s : Set (Finset Nat) × Prop) : Prop := s.2
  have hOK (x : Nat) (hx : x ∈ Available a k) :
      OK (Rall x) ↔ ¬ Losing a k (board a k x {d | Gap a k d}) := by
    change (¬ (x ∈ Available a k ∧ LegalSuffix a k x (G x) ∧ Losing a k (board a k x (G x)))) ↔ _
    rw [hBoard]
    exact ⟨fun h hb => h ⟨hx,hGC x,hb⟩, fun h hb => h hb.2.2⟩
  have gav (x : ℕ) (hx : g < x) : x ∈ Available a k := ⟨by omega,hgen x hx⟩
  have hMem {x : ℕ} (hx : g < x) {C : Finset ℕ} (hC : LegalSuffix a k x C) :
      C ∈ R x ↔ Losing a k (board a k x C) := by
    exact ⟨fun h => h.2.2, fun h => ⟨gav x hx,hC,h⟩⟩
  have pre : ∀ x < u+g, OK (Rall x) := by
    intro x hxu
    by_cases hx : x ∈ Available a k
    · exact (hOK x hx).mpr (hprefix x hxu hx)
    · exact fun h => hx h.1
  have same : ∀ x, u ≤ x → x < u+g → Rall (x-(u-l)) = Rall x := by
    intro x hux hxu
    have hsame : R (x-(u-l)) = R x := by
      ext C
      by_cases hC : LegalSuffix a k (x-(u-l)) C
      · have hCx : LegalSuffix a k x C := by
          have h := (legal_suffix_shift (t:=u-l) hgen (show g < x-(u-l) by omega)).mp hC
          rwa [show x-(u-l)+(u-l)=x by omega] at h
        rw [hMem (by omega) hC, hMem (by omega) hCx]
        have h₁ : x-(u-l)=l+(x-u) := by omega
        have h₂ : x=u+(x-u) := by omega
        have hh := hwin (x-u) (by omega) C (h₁ ▸ hC)
        rwa [← h₂, ← h₁] at hh
      · refine ⟨fun h => (hC h.2.1).elim, fun h => (hC ?_).elim⟩
        apply (legal_suffix_shift (t:=u-l) hgen (show g < x-(u-l) by omega)).mpr
        rw [show x-(u-l)+(u-l)=x by omega]
        exact h.2.1
    dsimp [Rall]
    rw [hsame, hGH _ (by omega), hGH x (by omega)]
  have step : ∀ x, u+g ≤ x → (∀ y < x, OK (Rall y)) →
      (∀ y, x-g ≤ y → y < x → Rall (y-(u-l)) = Rall y) →
      Rall (x-(u-l)) = Rall x := by
    intro x hxu hk hnear
    let p := u-l
    let v := x-p
    have hpvx : v+p=x := by dsimp [v,p]; omega
    have hsame : R (x-(u-l)) = R x := by
      ext C
      by_cases hC : LegalSuffix a k v C
      · have hCx : LegalSuffix a k x C := hpvx ▸ (legal_suffix_shift hgen (show g < v by dsimp [v,p]; omega)).mp hC
        rw [hMem (by omega) hC, hMem (by omega) hCx]
        have hprevious (z : Nat) (hn : v-g ≤ z) (hzv : z < v)
            (D : Set Nat) (hD : LegalSuffix a k z D) :
            Losing a k (board a k z D) ↔ Losing a k (board a k (z+p) D) := by
          let F := (Finset.range (g+1)).filter (fun d => d ∈ D)
          have hF : (F : Set Nat) = D := by
            ext d
            constructor
            · intro hf
              exact (Finset.mem_filter.mp hf).2
            · intro hd
              have hle : d ≤ g := by
                by_contra! hn
                exact (hD.1 d hd).1.2 (hgen d hn)
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd⟩
          have hFD : LegalSuffix a k z F := hF.symm ▸ hD
          have hFDp : LegalSuffix a k (z+p) F :=
            (legal_suffix_shift hgen (show g < z by dsimp [v,p] at hn; omega)).mp hFD
          have he := congrArg Prod.fst (hnear (z+p) (by dsimp [v,p] at hn; omega) (by omega))
          change R (z+p-(u-l)) = R (z+p) at he
          rw [show z+p-(u-l)=z by dsimp [p]; omega] at he
          rw [← hF, ← hMem (by dsimp [v,p] at hn; omega) hFD,
            ← hMem (by dsimp [v,p] at hn ⊢; omega) hFDp, he]
        have hopen : ∀ y < v+p, y ∈ Available a k →
            ¬ Losing a k (board a k y {d | Gap a k d}) := by
          intro y hy hyv
          exact (hOK y hyv).mp (hk y (by omega))
        have hh := losing_legal_row_shift hgen (show g < v-g by dsimp [v,p]; omega)
          hprevious hopen C hC
        simpa only [hpvx] using hh
      · refine ⟨fun h => (hC h.2.1).elim, fun h => (hC ?_).elim⟩
        exact (legal_suffix_shift hgen (show g < v by dsimp [v,p]; omega)).mpr (hpvx ▸ h.2.1)
    dsimp [Rall]
    rw [hsame, hGH _ (by omega), hGH x (by omega)]
  have all := (no_opening_loss_of_window Rall OK hlu pre same step).1
  exact losing_available_of_all_openings hgen (fun y hy => (hOK y hy).mp (all y))

end IntervalChomp.Periodic

#print axioms IntervalChomp.Periodic.losing_available_of_legal_repeat
