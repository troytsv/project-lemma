module

public import Lemma038.StableFirst
public import Lemma038.StablePath
public import Lemma038.StableTarget

@[expose] public section

/-! The sharper charge bound. Once there are two forks no direct
cycle remains, and a third fork is impossible. -/
namespace AbelianFour.Stability
open AbelianTriple Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T : Finset G} {y s a b c : G}

omit [AddCommGroup G] in
private lemma missing (f : G → Prop) (n : T.card = 4) (hs : s ∈ T)
    (ha : a ∈ T) (ne : s ≠ a) (absent : ¬ f a) :
    ((T.erase s).filter f).card ≤ 2 := by
  have m : a ∈ T.erase s := mem_erase.mpr ⟨ne.symm,ha⟩
  have sub : (T.erase s).filter f ⊆ (T.erase s).erase a := by
    intro p hp
    obtain ⟨h,pay⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun e => absent (e ▸ pay),h⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem m,card_erase_of_mem hs,n]

private lemma cleared (h : Four T s a b c) (ca : ¬ C S T y a)
    (cb : ¬ C S T y b) (cc : ¬ C S T y c) : (Cslot S T y s).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨mem,d⟩ := mem_filter.mp hp
  obtain ⟨ne,m⟩ := mem_erase.mp mem
  rcases h.cases p m with e|e|e|e <;> subst p
  · exact ne rfl
  · exact ca d
  · exact cb d
  · exact cc d

private lemma first_bound (ap : Free S) (ft : Free T) (n : T.card = 4)
    (hy : y ∈ S) (h : Four T s a b c) (m : First S y (a-s) (b-s) (c-s)) :
    (Cslot S T y s).card + 2 * (Vslot S T y s).card ≤ 4 := by
  obtain ⟨ca,cb,cc⟩ := first_no_direct h m
  have V2 : (Vslot S T y s).card ≤ 2 := by
    by_cases vb : V S T y s b
    · exact missing _ n h.ha h.hd h.ad (first_no_three ap ft hy h m vb)
    · exact missing _ n h.ha h.hc h.ac vb
  rw [cleared h ca cb cc]
  omega

private lemma path_bound (ap : Free S) (ft : Free T) (sep : Separate T)
    (n : T.card = 4) (hy : y ∈ S) (no : NoFirst S T y s)
    (h : Four T s a b c) (ab : Edge S T y s a b c) (bc : Edge S T y s b c a) :
    (Cslot S T y s).card + 2 * (Vslot S T y s).card ≤ 4 := by
  have g := Fund.last h.swap
  obtain ⟨ad,bb,ca⟩ := path_exclusion ap ft sep hy h ab bc
  have cb := edge_second g bc bb
  have cc := edge_third ap ft sep hy h ab ad
  have vc : ¬ V S T y s c := by
    intro v
    rcases v.arrows (Fund.last h).swap no with e|e
    · exact (path_exclusion ap ft sep hy g bc e).1.absent bb.below
    · exact opposite ap hy h.cd bc.sole.2.1 e.sole.2.1
  have V2 : (Vslot S T y s).card ≤ 2 := missing _ n h.ha h.hd h.ad vc
  rw [cleared h ca cb cc]
  omega

private lemma target_bound (ap : Free S) (ft : Free T) (sep : Separate T)
    (n : T.card = 4) (hy : y ∈ S) (no : NoFirst S T y s)
    (h : Four T s a b c) (ab : Edge S T y s a b c) (cb : Edge S T y s c b a) :
    (Cslot S T y s).card + 2 * (Vslot S T y s).card ≤ 4 := by
  have ca : ¬ C S T y a := fun d => shared h.rot d ab.sole.2.1 cb.sole.2.1
  have cc : ¬ C S T y c := fun d =>
    shared (Fund.front h.rot.swap).swap d cb.sole.2.1 ab.sole.2.1
  have mid := target_exclusion ap ft sep hy h ab cb
  have vb : ¬ V S T y s b := by
    intro v
    rcases v.arrows h.swap no with e|e
    · exact opposite ap hy h.bc ab.sole.2.1 e.sole.2.1
    · exact opposite ap hy h.cd.symm cb.sole.2.1 e.sole.2.1
  have V2 : (Vslot S T y s).card ≤ 2 := missing _ n h.ha h.hc h.ac vb
  rw [cleared h ca mid cc]
  omega

/-- A single occupied fork slot blocks at least one cycle slot. -/
private lemma one_misses (ap : Free S) (ft : Free T) (sep : Separate T)
    (n : T.card = 4) (hy : y ∈ S) (no : NoFirst S T y s)
    (v : V S T y s a) : (Cslot S T y s).card ≤ 2 := by
  obtain ⟨b,c,h,f⟩ := v.named
  have e := f.resolve_left (no _ _ _ h)
  rcases e.cases with ⟨B,_⟩|D
  · exact missing _ n h.ha h.hb h.ab (edge_second h e B)
  · exact missing _ n h.ha h.hd h.ad (edge_third ap ft sep hy h e D)

/-- The estimate on occupied slots works even before testing whether
the shift s is a singleton. -/
theorem simultaneous (ap : Free S) (ft : Free T) (n : T.card = 4) (sep : Separate T)
    (hy : y ∈ S) (hs : s ∈ T) :
    (Cslot S T y s).card + 2 * (Vslot S T y s).card ≤ 4 := by
  by_cases no : NoFirst S T y s
  · by_cases two : 1 < (Vslot S T y s).card
    · obtain ⟨i,ip,j,jp,ij⟩ := one_lt_card.mp two
      obtain ⟨it,vi⟩ := mem_filter.mp ip
      obtain ⟨jt,vj⟩ := mem_filter.mp jp
      obtain ⟨si,hi⟩ := mem_erase.mp it
      obtain ⟨sj,hj⟩ := mem_erase.mp jt
      obtain ⟨k,h⟩ := four_extend n hs hi hj si.symm sj.symm ij
      rcases vi.arrows h no with e|e <;> rcases vj.arrows h.swap no with f|f
      · exact (opposite ap hy ij e.sole.2.1 f.sole.2.1).elim
      · exact path_bound ap ft sep n hy no h e f
      · exact path_bound ap ft sep n hy no h.swap f e
      · exact target_bound ap ft sep n hy no (Fund.last h) e f
    by_cases one : 0 < (Vslot S T y s).card
    · obtain ⟨p,hp⟩ := card_pos.mp one
      have L := one_misses ap ft sep n hy no (mem_filter.mp hp).2
      omega
    have L : (Cslot S T y s).card ≤ (T.erase s).card := card_filter_le _ _
    rw [card_erase_of_mem hs,n] at L
    omega
  · by_contra bad
    exact no (fun _ _ _ h m => bad (first_bound ap ft n hy h m))

theorem sharp_budget (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sep : Separate T) : Budget S T 4 :=
  fun _ hy _ hs _ => simultaneous ap ft n sep hy hs

theorem separate_gap (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sep : Separate T) : S.card ≤ 24 * ((sums S T).card - 2*S.card) := by
  have upper := tally ap ft n sep (sharp_budget ap ft n sep)
  obtain ⟨one,three⟩ := budgets ap ft n
  omega

theorem nonrectangle_gap (ap : Free S) (ft : Free T) (n : T.card = 4)
    (off : ¬ Rectangle T) : S.card ≤ 24 * ((sums S T).card - 2*S.card) :=
  separate_gap ap ft n (separate_of_not_rectangle ft n off)

end AbelianFour.Stability
