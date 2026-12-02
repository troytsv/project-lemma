import Symbolic

namespace IntervalChomp.Periodic.Symbolic

private theorem not_true (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide

def sem (a k n : Nat) : Bool := decide (n % a ≤ n / a * k)
def av (a k n : Nat) : Bool := decide (0 < n) && sem a k n
def gap (a k n : Nat) : Bool := decide (0 < n) && !sem a k n

theorem sem_spec {a k n : Nat} (ha : 0 < a) : sem a k n = true ↔ Generated a k n := by
  simp [sem,generated_iff_mod_le ha]

theorem av_spec {a k n : Nat} (ha : 0 < a) : av a k n = true ↔ n ∈ Available a k := by
  simp [av,Available,sem_spec ha]

theorem gap_spec {a k n : Nat} (ha : 0 < a) : gap a k n = true ↔ Gap a k n := by
  simp only [gap,Gap,Bool.and_eq_true,decide_eq_true_eq,not_true]
  exact and_congr_right fun _ => (Bool.eq_false_iff.trans (not_congr (sem_spec ha)))

noncomputable def assignment (C : Set Nat) (d : Nat) : Bool :=
  haveI := Classical.propDecidable
  decide (d ∈ C)

theorem assignment_spec (C : Set Nat) (d : Nat) : assignment C d = true ↔ d ∈ C := by
  simp [assignment]

def lit (d : Nat) : Bdd := .test d .no .yes

@[simp] theorem eval_lit (C : Set Nat) (d : Nat) :
    (lit d).eval (assignment C) = assignment C d := by
  simp [lit,Bdd.eval]

def legal (a k x y : Nat) : Bdd :=
  if av a k y then
    if y < x then .yes
    else if gap a k (y-x) then lit (y-x) else .no
  else .no

theorem legal_spec {a k x y : Nat} {C : Set Nat} (ha : 0 < a)
    (hc : ∀ d ∈ C, Gap a k d) :
    (legal a k x y).eval (assignment C) = true ↔ y ∈ board a k x C := by
  unfold legal
  rw [show (y ∈ board a k x C) ↔
    (y ∈ Available a k ∧ (y < x ∨ ∃ d ∈ C, y = x+d)) from Iff.rfl]
  by_cases hv : av a k y = true
  · have hal := (av_spec ha).mp hv
    by_cases hl : y < x
    · simp [hv,hl,hal,Bdd.eval]
    · simp only [hv,hl,hal,ite_true,ite_false,true_and,false_or]
      by_cases hg : gap a k (y-x) = true
      · simp only [hg,ite_true,eval_lit,assignment_spec]
        refine ⟨fun hy => ⟨y-x,hy,by omega⟩, ?_⟩
        rintro ⟨d,hd,rfl⟩
        simpa using hd
      · have hf : gap a k (y-x) = false := Bool.eq_false_iff.mpr hg
        simp only [hf,ite_false,Bdd.eval,Bool.false_eq_true,false_iff]
        rintro ⟨d,hd,rfl⟩
        exact hg ((gap_spec ha).mpr (by simpa using hc d hd))
  · have hf : av a k y = false := Bool.eq_false_iff.mpr hv
    simp [hf,Bdd.eval, ← av_spec ha]

def remap (a k x y d : Nat) : Bool ⊕ Nat :=
  let z := min x y + d
  if gap a k d && av a k z && !(decide (y ≤ z) && sem a k (z-y)) then
    if z < x then .inl true
    else if gap a k (z-x) then .inr (z-x) else .inl false
  else .inl false

theorem remap_spec {a k x y : Nat} {C : Set Nat} (ha : 0 < a)
    (hc : ∀ d ∈ C, Gap a k d) :
    (fun d => (remap a k x y d).elim id (assignment C)) =
      assignment (suffix a k x y C) := by
  funext d
  apply Bool.eq_iff_iff.mpr
  rw [assignment_spec]
  let z := min x y+d
  have hb : (gap a k d && av a k z && !(decide (y ≤ z) && sem a k (z-y))) = true ↔
      Gap a k d ∧ z ∈ Available a k ∧ ¬ (y ≤ z ∧ Generated a k (z-y)) := by
    simp only [Bool.and_eq_true, gap_spec ha, av_spec ha, and_assoc, not_true]
    have hs : (decide (y ≤ z) && sem a k (z-y)) = true ↔ y ≤ z ∧ Generated a k (z-y) := by
      simp [Bool.and_eq_true,sem_spec ha]
    exact and_congr_right fun _ => and_congr_right fun _ => Bool.eq_false_iff.trans (not_congr hs)
  by_cases good : (gap a k d && av a k z && !(decide (y ≤ z) && sem a k (z-y))) = true
  · obtain ⟨hd,hav,hcut⟩ := hb.mp good
    have hiff : d ∈ suffix a k x y C ↔ z < x ∨ ∃ e ∈ C, z=x+e := by
      change (Gap a k d ∧ ((z ∈ Available a k ∧ (z < x ∨ ∃ e ∈ C, z=x+e)) ∧ ¬ (y ≤ z ∧ Generated a k (z-y)))) ↔ _
      exact ⟨fun h => h.2.1.2, fun h => ⟨hd,⟨hav,h⟩,hcut⟩⟩
    rw [hiff]
    unfold remap
    change ((if _ then _ else _ : Bool ⊕ Nat).elim id (assignment C) = true) ↔ _
    rw [show min x y+d=z from rfl, good]
    by_cases hlt : z < x
    · simp [hlt]
    · simp only [hlt,ite_false,false_or]
      by_cases hgap : gap a k (z-x) = true
      · simp only [hgap,ite_true,Sum.elim_inr,assignment_spec]
        refine ⟨fun hh => ⟨z-x,hh,by omega⟩,?_⟩
        rintro ⟨e,he,heq⟩
        rwa [show z-x=e by omega]
      · have hf : gap a k (z-x) = false := Bool.eq_false_iff.mpr hgap
        simp [hf]
        intro e he heq
        exact hgap ((gap_spec ha).mpr ((show z-x=e by omega).symm ▸ hc e he))
  · have hf := Bool.eq_false_iff.mpr good
    unfold remap
    change ((if _ then _ else _ : Bool ⊕ Nat).elim id (assignment C) = true) ↔ _
    rw [show min x y+d=z from rfl,hf]
    simp only [Bool.false_eq_true,ite_false,Sum.elim_inl,id_eq,false_iff]
    intro h
    exact good (hb.mpr ⟨h.1,h.2.1.1,h.2.2⟩)

def allBdd (fuel : Nat) : List Bdd → Option Bdd
  | [] => some .yes
  | b::bs => do
    let s ← allBdd fuel bs
    b.meet fuel s

theorem allBdd_spec {fuel : Nat} {bs : List Bdd} {b : Bdd}
    (h : allBdd fuel bs = some b) (a : Nat → Bool) :
    b.eval a = bs.all (Bdd.eval a) := by
  induction bs generalizing b with
  | nil => simp [allBdd] at h; subst b; rfl
  | cons head tail ih =>
    simp only [allBdd] at h
    cases ht : allBdd fuel tail with
    | none => simp [ht] at h
    | some child =>
      simp only [ht] at h
      rw [Bdd.eval_meet h, ih ht]
      rfl

def domainClauses (a k g x : Nat) : List Bdd :=
  let gs := (List.range (g+1)).filter (gap a k)
  gs.flatMap fun d =>
    if av a k (x+d) then
      (gs.filter fun e => av a k (x+e) && decide (e < d) && sem a k (d-e)).map fun e =>
        .test e (lit d).compl .yes
    else [(lit d).compl]

theorem domainClauses_spec {a k g x : Nat} {C : Set Nat} (ha : 0 < a)
    (hC : LegalSuffix a k x C) :
    (domainClauses a k g x).all (Bdd.eval (assignment C)) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  simp only [domainClauses,List.mem_flatMap] at hb
  obtain ⟨d,hd,hm⟩ := hb
  by_cases hav : av a k (x+d) = true
  · simp only [hav,ite_true,List.mem_map] at hm
    obtain ⟨e,he,rfl⟩ := hm
    simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq, gap_spec ha,av_spec ha,sem_spec ha] at he
    cases eq : assignment C e
    · have hn : assignment C d = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have hdr := (assignment_spec C d).mp ht
        have her := hC.2 hdr he.1.2 he.2.1.1 (by omega) he.2.2
        exact Bool.noConfusion (eq.symm.trans ((assignment_spec C e).mpr her))
      simp [Bdd.eval,eq,Bdd.eval_compl,hn]
    · simp [Bdd.eval,eq]
  · have hf := Bool.eq_false_iff.mpr hav
    simp only [hf,Bool.false_eq_true,ite_false,List.mem_singleton] at hm
    subst b
    have hn : assignment C d = false := by
      apply Bool.eq_false_iff.mpr
      intro hx
      exact hav ((av_spec ha).mpr (hC.1 d ((assignment_spec C d).mp hx)).2)
    simp [Bdd.eval_compl,hn]

def compiledActions (a k g x : Nat) (profile : Nat → Bdd) : List Action :=
  ((List.range (x+g+1)).filter (fun y => decide (x ≤ y+g))).map fun y =>
    ⟨legal a k x y,profile (min x y),remap a k x y⟩

theorem compiled_actions_spec {a k g x : Nat} {C : Set Nat} (ha : 0 < a)
    (hC : LegalSuffix a k x C) (profile : Nat → Bdd) :
    ((compiledActions a k g x profile).any (fun m => m.legal.eval (assignment C) &&
      m.childLosing.eval (fun d => (m.remap d).elim id (assignment C)))) = true ↔
    ∃ y ∈ board a k x C, x ≤ y+g ∧ y ≤ x+g ∧
      (profile (min x y)).eval (assignment (suffix a k x y C)) = true := by
  have hc : ∀ d ∈ C, Gap a k d := fun d hd => (hC.1 d hd).1
  simp only [compiledActions,List.any_eq_true,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,⟨y,⟨hb,hn⟩,rfl⟩,hl,hp⟩
    refine ⟨y,(legal_spec ha hc).mp hl,hn,by omega,?_⟩
    rwa [remap_spec ha hc] at hp
  · rintro ⟨y,hl,hn,hu,hp⟩
    refine ⟨_,⟨y,⟨by omega,hn⟩,rfl⟩,(legal_spec ha hc).mpr hl,?_⟩
    rwa [remap_spec ha hc]

def checkProfile (fuel a k g x : Nat) (profile : Nat → Bdd) : Option Bdd := do
  let domain ← allBdd fuel (domainClauses a k g x)
  losing fuel domain (compiledActions a k g x profile)

theorem checkProfile_spec {fuel a k g x : Nat} {C : Set Nat} {profile : Nat → Bdd}
    (ha : 0 < a) (hC : LegalSuffix a k x C)
    (ok : checkProfile fuel a k g x profile = some (profile x)) :
    (profile x).eval (assignment C) = true ↔
    ¬ ∃ y ∈ board a k x C, x ≤ y+g ∧ y ≤ x+g ∧
      (profile (min x y)).eval (assignment (suffix a k x y C)) = true := by
  unfold checkProfile at ok
  cases hd : allBdd fuel (domainClauses a k g x) with
  | none => simp [hd] at ok
  | some domain =>
    simp only [hd] at ok
    rw [losing_spec ok,allBdd_spec hd,domainClauses_spec ha hC,Bool.true_and,not_true,Bool.eq_false_iff]
    exact not_congr (compiled_actions_spec ha hC profile)

def fullSuffix (a k g x : Nat) : Finset Nat :=
  (Finset.range (g+1)).filter (fun d => gap a k d && av a k (x+d))

theorem mem_fullSuffix {a k g x d : Nat} (ha : 0 < a)
    (hgen : ∀ d, g < d → Generated a k d) :
    d ∈ fullSuffix a k g x ↔ Gap a k d ∧ x+d ∈ Available a k := by
  simp only [fullSuffix,Finset.mem_filter,Finset.mem_range,Bool.and_eq_true,gap_spec ha,av_spec ha]
  exact ⟨And.right, fun h => ⟨by by_contra! hn; exact h.1.2 (hgen d (by omega)),h⟩⟩

theorem full_legal {a k g x : Nat} (ha : 0 < a)
    (hgen : ∀ d, g < d → Generated a k d) :
    LegalSuffix a k x (fullSuffix a k g x) :=
  ⟨fun _ hd => (mem_fullSuffix ha hgen).mp hd,
    fun _ _ _ he hv _ _ => (mem_fullSuffix ha hgen).mpr ⟨he,hv⟩⟩

theorem full_board {a k g x : Nat} (ha : 0 < a)
    (hgen : ∀ d, g < d → Generated a k d) :
    board a k x (fullSuffix a k g x) = board a k x {d | Gap a k d} := by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1,hz.2.imp_right ?_⟩
    rintro ⟨d,hd,rfl⟩
    exact ⟨d,((mem_fullSuffix ha hgen).mp hd).1,rfl⟩
  · intro hz
    refine ⟨hz.1,hz.2.imp_right ?_⟩
    rintro ⟨d,hd,rfl⟩
    exact ⟨d,(mem_fullSuffix ha hgen).mpr ⟨hd,hz.1⟩,rfl⟩

def openingLabel (a k g x : Nat) (profile : Nat → Bdd) : Bool :=
  (profile x).eval (fun d => gap a k d && av a k (x+d) && decide (d ≤ g))

theorem openingLabel_spec {a k g x : Nat} (profile : Nat → Bdd) :
    openingLabel a k g x profile = (profile x).eval (assignment (fullSuffix a k g x)) := by
  unfold openingLabel
  congr 1
  funext d
  apply Bool.eq_iff_iff.mpr
  rw [assignment_spec]
  change _ ↔ d ∈ fullSuffix a k g x
  simp only [fullSuffix,Finset.mem_filter,Finset.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨by omega,h.1⟩,fun h => ⟨h.2,by omega⟩⟩

theorem classifyPrefix {fuel a k g cap : Nat} {profile : Nat → Bdd}
    (ha : 0 < a) (hgen : ∀ d, g < d → Generated a k d)
    (hcheck : ∀ x < cap, x ∈ Available a k → checkProfile fuel a k g x profile = some (profile x))
    (hopen : ∀ x < cap, x ∈ Available a k → openingLabel a k g x profile = false) :
    ∀ x < cap, x ∈ Available a k → ∀ C : Finset Nat, LegalSuffix a k x C →
      (Losing a k (board a k x C) ↔ (profile x).eval (assignment C) = true) := by
  classical
  intro x
  induction x using Nat.strong_induction_on with
  | ind x outer =>
    intro hx xav C
    induction C using Finset.strongInduction with
    | H C inner =>
      intro hC
      have hc : ∀ d ∈ C, Gap a k d := fun d hd => (hC.1 d hd).1
      rw [bounded_losing_iff_children (legal_board_bound hgen hc),checkProfile_spec ha hC (hcheck x hx xav)]
      have precedes (y : Nat) (hy : y ∈ board a k x C) :
          Losing a k (move a k (board a k x C) y) ↔
            (profile (min x y)).eval (assignment (suffix a k x y C)) = true := by
        have hleg := legal_suffix_of_move (y:=y) hC
        let D := (Finset.range (g+1)).filter (fun d => d ∈ suffix a k x y C)
        have he : (D : Set Nat) = suffix a k x y C := by
          ext d
          constructor
          · intro dh
            exact (Finset.mem_filter.mp dh).2
          · intro dh
            have hl : d ≤ g := by
              by_contra! hn
              exact dh.1.2 (hgen d hn)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),dh⟩
        rw [move_board hc,← he]
        rw [← he] at hleg
        by_cases hlow : y < x
        · rw [Nat.min_eq_right (by omega)] at hleg ⊢
          exact outer y hlow (by omega) hy.1 D hleg
        · have heq : x ≠ y := by
            intro h
            subst y
            rcases hy.2 with hh | ⟨d,hd,hdx⟩
            · omega
            · have := (hc d hd).1
              omega
          have hhigh : x < y := by omega
          have hss : D ⊂ C := by
            rw [← Finset.coe_ssubset, he]
            exact high_move_suffix_smaller hhigh hy
          rw [Nat.min_eq_left (by omega)] at hleg ⊢
          exact inner D hss hleg
      constructor
      · intro h hh
        obtain ⟨y,hy,_,_,hp⟩ := hh
        exact h y hy ((precedes y hy).mpr hp)
      · intro h y hy hl
        by_cases hfar : y+g < x
        · rw [far_move hgen hfar,opening_board,← full_board ha hgen] at hl
          have he := (outer y (by omega) (by omega) hy.1 (fullSuffix a k g y) (full_legal ha hgen)).mp hl
          rw [← openingLabel_spec profile] at he
          exact Bool.noConfusion (he.symm.trans (hopen y (by omega) hy.1))
        · have hu : y ≤ x+g := Nat.le_of_lt_succ (legal_board_bound hgen hc y hy)
          exact h ⟨y,hy,by omega,hu,(precedes y hy).mp hl⟩

theorem fromProfiles {fuel a k g l u : Nat} {profile : Nat → Bdd}
    (ha : 0 < a) (hgl : g < l) (hlu : l < u)
    (hgen : ∀ d, g < d → Generated a k d)
    (hcheck : ∀ x < u+g, x ∈ Available a k → checkProfile fuel a k g x profile = some (profile x))
    (hopen : ∀ x < u+g, x ∈ Available a k → openingLabel a k g x profile = false)
    (hwindow : ∀ n < g, profile (l+n) = profile (u+n)) :
    Losing a k (Available a k) := by
  have classify := classifyPrefix ha hgen hcheck hopen
  apply losing_available_of_legal_repeat hgen hgl hlu
  · intro x hx hav
    rw [← full_board ha hgen, classify x hx hav _ (full_legal ha hgen), ← openingLabel_spec profile,
      hopen x hx hav]
    decide
  · intro n hn C hc
    have avLeft : l+n ∈ Available a k := ⟨by omega,hgen _ (by omega)⟩
    have avRight : u+n ∈ Available a k := ⟨by omega,hgen _ (by omega)⟩
    have hc' : LegalSuffix a k (u+n) C := by
      have hh := (legal_suffix_shift (t:=u-l) hgen (show g < l+n by omega)).mp hc
      rwa [show l+n+(u-l)=u+n by omega] at hh
    rw [classify _ (by omega) avLeft C hc, classify _ (by omega) avRight C hc', hwindow n hn]

end IntervalChomp.Periodic.Symbolic

#print axioms IntervalChomp.Periodic.Symbolic.fromProfiles
