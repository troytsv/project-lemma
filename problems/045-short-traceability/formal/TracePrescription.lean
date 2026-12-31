import TraceWords

/- A fixed prescription that rules out strict tracing at length t + 2.
   A supplier can be used more than once. The resulting coalition cannot
   contain duplicate words. No lower bound on the alphabet is needed. -/
namespace ShortTrace
set_option autoImplicit false

variable {n q t : Nat} {C : Code n q} {x : Word n q}

def Defeat (C : Code n q) (t : Nat) (x : Word n q) : Prop :=
  x ∈ C ∧ ∃ (Y : Code n q) (z : Word n q),
    Y.Nodup ∧ Y ≠ [] ∧ Y.length ≤ t ∧ Y ⊆ C ∧ x ∉ Y ∧ Desc Y z ∧
    ∀ y ∈ Y, agree y z ≤ agree x z

theorem Defeat.not_traces (d : Defeat C t x) : ¬ Traces C t := by
  obtain ⟨hx, Y, z, nd, ne, size, sub, out, desc, weak⟩ := d
  intro h
  obtain ⟨y, hy, win⟩ := h Y nd ne size sub z desc x hx out
  exact Nat.not_lt_of_ge (weak y hy) win

/-- On the fixed set count matches. Elsewhere allow every marked position. -/
def Guard (C : Code n q) (S : List (Fin n)) (g y : Word n q) : Prop :=
  TwoSlots (fun i => (i ∈ S ∧ y i = g i) ∨ (i ∉ S ∧ Mark C y i))

private theorem positions (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero =>
    rw [List.finRange_zero]
    exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i, _, e⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero i e
    · unfold List.Nodup at ih ⊢
      exact List.pairwise_map.mpr (ih.imp (fun h e => h (Fin.succ_inj.mp e)))

private theorem mem_hits {z : Word n q} {i : Fin n} : i ∈ hits x z ↔ x i = z i := by
  simp [hits]

private theorem score_high {a b : Fin n} {z : Word n q}
    (ne : a ≠ b) (ha : x a = z a) (hb : x b = z b) : 2 ≤ agree x z := by
  have nd : [a,b].Nodup := by simp [ne]
  have sub : [a,b] ⊆ hits x z := by
    intro i hi
    rw [mem_hits]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  exact nd.length_le_of_subset sub

private theorem score_low {z : Word n q} (p : TwoSlots (fun i => x i = z i)) :
    agree x z ≤ 2 := by
  obtain ⟨a,b,h⟩ := p
  have sub : hits x z ⊆ [a,b] := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact h i (mem_hits.mp hi)
  have nd : (hits x z).Nodup := List.Nodup.sublist List.filter_sublist (positions n)
  exact nd.length_le_of_subset sub

/-- Keep the actual used words once, in their order in the code. -/
theorem Defeat.of_suppliers {L : Code n q} {z : Word n q}
    (nd : C.Nodup) (hx : x ∈ C) (a : Fin n) (size : L.length ≤ t)
    (safe : ∀ y ∈ L, y ∈ C ∧ y ≠ x) (made : Desc L z)
    (weak : ∀ y ∈ L, agree y z ≤ agree x z) : Defeat C t x := by
  classical
  let Y := C.filter (fun y => decide (y ∈ L))
  have mem (y : Word n q) : y ∈ Y ↔ y ∈ L := by
    constructor
    · intro hy
      exact of_decide_eq_true (List.mem_filter.mp hy).2
    · intro hy
      exact List.mem_filter.mpr ⟨(safe y hy).1, decide_eq_true hy⟩
  have yn : Y.Nodup := List.Nodup.sublist List.filter_sublist nd
  have sub : Y ⊆ L := by
    intro y hy
    exact (mem y).mp hy
  have yz : Desc Y z := by
    intro i
    obtain ⟨y,hy,e⟩ := made i
    exact ⟨y, (mem y).mpr hy, e⟩
  refine ⟨hx, Y, z, yn, ?_, Nat.le_trans (yn.length_le_of_subset sub) size, ?_, ?_, yz, ?_⟩
  · intro empty
    obtain ⟨y,hy,_⟩ := yz a
    rw [empty] at hy
    exact List.not_mem_nil hy
  · intro y hy
    exact (safe y (sub hy)).1
  · intro hy
    exact (safe x (sub hy)).2 rfl
  · intro y hy
    exact weak y (sub hy)

private theorem other_marked (rep : Repeated C) (x : Word n q) (i : Fin n) :
    ∃ y, y ∈ C ∧ y ≠ x ∧ Mark C y i := by
  obtain ⟨u,hu,mark⟩ := rep i
  by_cases e : u = x
  · obtain ⟨v,hv,ne,equal⟩ := mark
    exact ⟨v,hv,fun h => ne (h.trans e.symm),u,hu,Ne.symm ne,equal.symm⟩
  · exact ⟨u,hu,e,mark⟩

/-- Prescribe S using P, saving two suppliers. Other positions use repeated
    letters. A score check is needed only for suppliers listed in P. -/
theorem prescribe (length : n = t + 2) (nd : C.Nodup) (rep : Repeated C)
    (lim : TwoMarks C) (hx : x ∈ C) (S : List (Fin n)) (P : Code n q) (g : Word n q)
    (distinct : S.Nodup) (save : P.length + 2 ≤ S.length)
    (other : ∀ y ∈ P, y ∈ C ∧ y ≠ x)
    (fill : ∀ i ∈ S, ∃ y ∈ P, y i = g i)
    (check : ∀ y ∈ P, Guard C S g y)
    (lead : ∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ x a = g a ∧ x b = g b) :
    Defeat C t x := by
  let f := fun i => Classical.choose (other_marked rep x i)
  have ok (i : Fin n) : f i ∈ C ∧ f i ≠ x ∧ Mark C (f i) i :=
    Classical.choose_spec (other_marked rep x i)
  let R := (List.finRange n).filter (fun i => decide (i ∉ S))
  have outside (i : Fin n) : i ∈ R ↔ i ∉ S := by simp [R]
  have rn : R.Nodup := List.Nodup.sublist List.filter_sublist (positions n)
  have sep : (R ++ S).Nodup := by
    refine List.nodup_append.mpr ⟨rn,distinct,?_⟩
    intro i hi j hj eq
    subst j
    exact (outside i).mp hi hj
  have allpos : R ++ S ⊆ List.finRange n := by
    intro i _
    exact List.mem_finRange i
  let L := P ++ R.map f
  have size : L.length ≤ t := by
    have le := sep.length_le_of_subset allpos
    rw [List.length_append, List.length_finRange] at le
    dsimp only [L]
    rw [List.length_append, List.length_map]
    omega
  have safe : ∀ y ∈ L, y ∈ C ∧ y ≠ x := by
    intro y hy
    rcases List.mem_append.mp hy with hp | hr
    · exact other y hp
    · obtain ⟨i, _, eq⟩ := List.mem_map.mp hr
      subst y
      exact ⟨(ok i).1,(ok i).2.1⟩
  let z : Word n q := fun i => if i ∈ S then g i else f i i
  have fixed (i : Fin n) (h : i ∈ S) : z i = g i := ite_eq_left h
  have rest (i : Fin n) (h : i ∉ S) : z i = f i i := ite_eq_right h
  have made : Desc L z := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨y, hy, e⟩ := fill i hi
      exact ⟨y, List.mem_append_left _ hy, e.trans (fixed i hi).symm⟩
    · exact ⟨f i, List.mem_append_right _ (List.mem_map.mpr
        ⟨i, (outside i).mpr hi, rfl⟩), (rest i hi).symm⟩
  have guards (y : Word n q) (hy : y ∈ C) : Guard C S g y := by
    by_cases hp : y ∈ P
    · exact check y hp
    obtain ⟨p,r,covers⟩ := lim y hy
    refine ⟨p,r,?_⟩
    intro i hi
    apply covers i
    rcases hi with ⟨hs,e⟩ | ⟨_,m⟩
    · obtain ⟨v,hv,ev⟩ := fill i hs
      exact ⟨v,(other v hv).1,fun eq => hp (eq ▸ hv),ev.trans e.symm⟩
    · exact m
  obtain ⟨a,b,ab,ha,hb,ea,eb⟩ := lead
  have high := score_high ab (ea.trans (fixed a ha).symm) (eb.trans (fixed b hb).symm)
  refine Defeat.of_suppliers nd hx a size safe made ?_
  intro y hy
  refine Nat.le_trans (score_low ?_) high
  obtain ⟨p,r,covers⟩ := guards y (safe y hy).1
  refine ⟨p,r,?_⟩
  intro i e
  apply covers i
  by_cases hi : i ∈ S
  · exact Or.inl ⟨hi, e.trans (fixed i hi)⟩
  · refine Or.inr ⟨hi,?_⟩
    by_cases eq : y = f i
    · rw [eq]
      exact (ok i).2.2
    · exact ⟨f i,(ok i).1,Ne.symm eq,(rest i hi).symm.trans e.symm⟩

private theorem add_slot (L : List (Fin n)) (p : Fin n) (short : L.length < n) :
    ∃ r, r ∉ L ∧ p ∈ r :: L := by
  by_cases hp : p ∈ L
  · have free : ∃ r : Fin n, r ∉ L := by
      apply Classical.byContradiction
      intro h
      have cover : List.finRange n ⊆ L := by
        intro i _
        exact Classical.byContradiction (fun e => h ⟨i,e⟩)
      have le := (positions n).length_le_of_subset cover
      rw [List.length_finRange] at le
      exact Nat.not_lt_of_ge le short
    obtain ⟨r,hr⟩ := free
    exact ⟨r,hr,List.mem_cons_of_mem r hp⟩
  · exact ⟨p,hp,List.mem_cons_self⟩

/-- Cover all remaining marks by two distinct positions. At n = 5 this
    takes the last two positions exactly, even when neither is marked. -/
theorem two_exterior {a b c : Fin n} {M : Fin n → Prop}
    (long : 5 ≤ n) (d : [c,a,b].Nodup) (few : TwoSlots M) :
    ∃ r s, [s,r,c,a,b].Nodup ∧ ∀ i, M i → i ∈ [s,r,c,a,b] := by
  obtain ⟨p,k,h⟩ := few
  obtain ⟨r,hr,pr⟩ := add_slot [c,a,b] p (Nat.lt_of_lt_of_le (by decide : 3 < 5) long)
  obtain ⟨s,hs,ks⟩ := add_slot [r,c,a,b] k (Nat.lt_of_lt_of_le (by decide : 4 < 5) long)
  refine ⟨r,s,List.nodup_cons.mpr ⟨hs,List.nodup_cons.mpr ⟨hr,d⟩⟩,?_⟩
  intro i hi
  rcases h i hi with rfl | rfl
  · exact List.mem_cons_of_mem s pr
  · exact ks

private theorem locked {M : Fin n → Prop} {a b : Fin n}
    (few : TwoSlots M) (ha : M a) (hb : M b) (ne : a ≠ b) :
    ∀ i, M i → i = a ∨ i = b := by
  obtain ⟨p,k,h⟩ := few
  intro i hi
  have hp := h a ha
  have hk := h b hb
  have he := h i hi
  grind only

private theorem misses {i : Fin n} {y d : Word n q}
    (priv : ¬ Mark C d i) (hy : y ∈ C) (ne : y ≠ d) : y i ≠ d i :=
  fun e => priv ⟨y,hy,ne,e⟩

private theorem closed_guard {S : List (Fin n)} {g y : Word n q} {p j : Fin n}
    (closed : ∀ i, Mark C y i → i ∈ S)
    (loc : ∀ i ∈ S, y i = g i → i = p ∨ i = j) : Guard C S g y := by
  refine ⟨p,j,?_⟩
  intro i hi
  rcases hi with ⟨hs,e⟩ | ⟨hs,m⟩
  · exact loc i hs e
  · exact False.elim (hs (closed i m))

/-- A twinless row x has matches at a,b supplied by u,v. If the suppliers
    are both marked at a third position c, no other row can be private at c
    under strict tracing. Here a proposed private w gives an actual defeat. -/
theorem common_exterior {a b c : Fin n} {u v w : Word n q}
    (length : n = t + 2) (ht : 3 ≤ t) (nd : C.Nodup) (rep : Repeated C)
    (lim : TwoMarks C) (hx : x ∈ C) (abc : [c,a,b].Nodup)
    (alone : ∀ y ∈ C, y ≠ x → y a = x a → y b ≠ x b)
    (hu : u ∈ C) (ux : u ≠ x) (ua : u a = x a) (uc : Mark C u c)
    (hv : v ∈ C) (vx : v ≠ x) (vb : v b = x b) (vc : Mark C v c)
    (hw : w ∈ C) (wx : w ≠ x) (wc : ¬ Mark C w c) : Defeat C t x := by
  have ne : c ≠ a ∧ c ≠ b ∧ a ≠ b := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at abc
    grind only
  have nu := alone u hu ux ua
  have nv : v a ≠ x a := fun e => alone v hv vx e vb
  have uv : u ≠ v := fun e => nu ((congrFun e b).trans vb)
  have uw : u ≠ w := fun e => wc (e ▸ uc)
  have vw : v ≠ w := fun e => wc (e ▸ vc)
  have uonly := locked (lim u hu) uc
    (show Mark C u a from ⟨x,hx,Ne.symm ux,ua.symm⟩) ne.1
  have vonly := locked (lim v hv) vc
    (show Mark C v b from ⟨x,hx,Ne.symm vx,vb.symm⟩) ne.2.1
  obtain ⟨r,s,ds,cover⟩ := two_exterior (by omega) abc (lim w hw)
  have rs : r ≠ c ∧ r ≠ a ∧ r ≠ b ∧ s ≠ c ∧ s ≠ a ∧ s ≠ b ∧ s ≠ r := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at ds
    grind only
  have ur : ¬ Mark C u r := by
    intro m
    have h := uonly r m
    grind only
  have vs : ¬ Mark C v s := by
    intro m
    have h := vonly s m
    grind only
  have us := misses vs hu uv
  have vr := misses ur hv (Ne.symm uv)
  have ucm := misses wc hu uw
  have vcm := misses wc hv vw
  have wr := misses ur hw (Ne.symm uw)
  have ws := misses vs hw (Ne.symm vw)
  let g : Word n q := fun i =>
    if i = r then u i else if i = s then v i else if i = c then w i else x i
  obtain ⟨rc,ra,rb,sc,sa,sb,sr⟩ := rs
  have ga : g a = x a := by simp [g, Ne.symm ra, Ne.symm sa, Ne.symm ne.1]
  have gb : g b = x b := by simp [g, Ne.symm rb, Ne.symm sb, Ne.symm ne.2.1]
  have gc : g c = w c := by simp [g, Ne.symm rc, Ne.symm sc]
  have gr : g r = u r := by simp [g]
  have gs : g s = v s := by simp [g, sr]
  refine prescribe length nd rep lim hx [s,r,c,a,b] [u,v,w] g ds (Nat.le_refl 5)
    ?_ ?_ ?_ ⟨a,b,ne.2.2,by simp,by simp,ga.symm,gb.symm⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨hu,ux⟩
    · exact ⟨hv,vx⟩
    · exact ⟨hw,wx⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨v,by simp,gs.symm⟩
    · exact ⟨u,by simp,gr.symm⟩
    · exact ⟨w,by simp,gc.symm⟩
    · exact ⟨u,by simp,ua.trans ga.symm⟩
    · exact ⟨v,by simp,vb.trans gb.symm⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h <;> subst y
    · refine closed_guard (p := a) (j := r) ?_ ?_
      · intro i hi
        rcases uonly i hi with rfl | rfl <;> simp
      · intro i hi e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        grind only
    · refine closed_guard (p := b) (j := s) ?_ ?_
      · intro i hi
        rcases vonly i hi with rfl | rfl <;> simp
      · intro i hi e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        grind only
    · by_cases wa : w a = x a
      · have wb := alone w hw wx wa
        refine closed_guard (p := a) (j := c) cover ?_
        intro i hi e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        grind only
      · refine closed_guard (p := b) (j := c) cover ?_
        intro i hi e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        grind only

end ShortTrace
