import Init

/- Watson's one-star layer at width four. A column gives two permitted
   symbols at each position. Each complete star label erases one position
   of a single word in all four possible ways. No parity rule is assumed. -/
namespace WatsonStars
set_option autoImplicit false

abbrev Word := Fin 4 → Fin 4

def Inside (a b x : Word) : Prop := ∀ i, x i = a i ∨ x i = b i

def Line (x y : Word) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

/-- A separate selection in every box. Each line has two endpoints. -/
def Admits (omitted : List Word) : Prop :=
  ∀ a b : Word, (∀ i, a i ≠ b i) →
    ∃ hit : Word → Prop,
      (∀ w, hit w → Inside a b w ∧ w ∉ omitted) ∧
      ∀ x y, Inside a b x → Inside a b y → Line x y → (hit x ↔ ¬hit y)

def eraseAt (w : Word) (p i : Fin 4) : Fin 5 :=
  if i = p then 4 else (w i).castSucc

def Lit (a b : Word) (row : Fin 4 → Fin 5) : Prop :=
  ∀ i, row i = 4 ∨ row i = (a i).castSucc ∨ row i = (b i).castSucc

/-- Containment is exactly the zero-safety test on all four rows. -/
theorem safe (a b w : Word) : (∀ p, Lit a b (eraseAt w p)) ↔ Inside a b w := by
  constructor
  · intro h i
    have other : ∀ j : Fin 4, ∃ p : Fin 4, j ≠ p := by decide +kernel
    obtain ⟨p, hp⟩ := other i
    have e := h p i
    rw [eraseAt, ite_eq_right hp] at e
    rcases e with e | e | e
    · have never : ∀ a : Fin 4, a.castSucc ≠ (4 : Fin 5) := by decide +kernel
      exact False.elim (never (w i) e)
    · exact Or.inl (Fin.castSucc_inj.mp e)
    · exact Or.inr (Fin.castSucc_inj.mp e)
  · intro h p i
    by_cases hi : i = p
    · rw [eraseAt, ite_eq_left hi]
      exact Or.inl rfl
    · rw [eraseAt, ite_eq_right hi]
      exact Or.inr ((h i).imp Fin.castSucc_inj.mpr Fin.castSucc_inj.mpr)

-- Every pair of words lies in a common box, even at equal coordinates.
private def partner (u v : Fin 4) : Fin 4 :=
  if u = v then (if u = 0 then 1 else 0) else v

private theorem extendPair : ∀ u v, u ≠ partner u v ∧ (v = u ∨ v = partner u v) := by
  decide +kernel

private def OneOf (P Q R : Prop) : Prop :=
  (P ∨ Q ∨ R) ∧ (P → ¬Q ∧ ¬R) ∧ (Q → ¬R)

private theorem path {a b c t u v w : Prop} (src : ¬t) (dst : ¬w)
    (leftEq : a ↔ (t ↔ u)) (midEq : b ↔ (u ↔ v)) (rightEq : c ↔ (v ↔ w))
    (diff : a → b → c → False) : OneOf a b c := by
  unfold OneOf
  grind only

-- Within a first-symbol slice two different omissions agree exactly once
-- in the remaining three positions. Walk those positions in order.
private theorem agree {D : List Word} (ok : Admits D) (x y : Word)
    (hx : x ∈ D) (hy : y ∈ D) (eq : x 0 = y 0) (ne : x ≠ y) :
    OneOf (x 1 = y 1) (x 2 = y 2) (x 3 = y 3) := by
  let b : Word := fun i => partner (x i) (y i)
  obtain ⟨hit, allowed, toggle⟩ := ok x b (fun i => (extendPair (x i) (y i)).1)
  have ix : Inside x b x := fun _ => Or.inl rfl
  have iy : Inside x b y := fun i => (extendPair (x i) (y i)).2
  have step (i : Fin 4) (s t : Word) (hs : Inside x b s) (ht : Inside x b t)
      (off : ∀ j, j ≠ i → s j = t j) : s i = t i ↔ (hit s ↔ hit t) := by
    constructor
    · intro e
      have st : s = t := by
        funext j
        by_cases h : j = i
        · subst j
          exact e
        · exact off j h
      rw [st]
    · intro same
      apply Classical.byContradiction
      intro diff
      have opp := toggle s t hs ht ⟨i, diff, off⟩
      have n : ¬hit t := fun h => opp.mp (same.mpr h) h
      exact n (same.mp (opp.mpr n))
  let u : Word := fun i => if i = 1 then y i else x i
  let v : Word := fun i => if i = 3 then x i else y i
  have iu : Inside x b u := by
    intro i
    dsimp only [u]
    split
    · exact iy i
    · exact ix i
  have iv : Inside x b v := by
    intro i
    dsimp only [v]
    split
    · exact ix i
    · exact iy i
  refine path (t := hit x) (u := hit u) (v := hit v) (w := hit y)
    (fun h => (allowed x h).2 hx) (fun h => (allowed y h).2 hy) ?_ ?_ ?_ ?_
  · exact step 1 x u ix iu (fun j hj => by simp [u, hj])
  · refine step 2 u v iu iv ?_
    intro j hj
    have cases' : j = 0 ∨ j = 1 ∨ j = 3 := by omega
    rcases cases' with rfl | rfl | rfl
    · exact eq
    · rfl
    · rfl
  · exact step 3 v y iv iy (fun j hj => by simp [v, hj])
  · intro h₁ h₂ h₃
    apply ne
    apply funext
    exact Fin.forall_fin_succ.mpr ⟨eq, Fin.forall_fin_succ.mpr ⟨h₁,
      Fin.forall_fin_succ.mpr ⟨h₂, Fin.forall_fin_one.mpr h₃⟩⟩⟩

private def Code (S : Word → Prop) (f : Word → Fin 4) : Prop :=
  ∀ x, S x → ∀ y, S y → f x = f y → x = y

private def Slice (S : Word → Prop) (p q r : Word → Fin 4) : Prop :=
  ∀ x, S x → ∀ y, S y → x ≠ y → OneOf (p x = p y) (q x = q y) (r x = r y)

private theorem rotate {S : Word → Prop} {p q r : Word → Fin 4}
    (h : Slice S p q r) : Slice S q r p := by
  intro x hx y hy ne
  have e := h x hx y hy ne
  unfold OneOf at e ⊢
  grind only

-- If three words share their p-value, then every word shares it.
-- Indeed, an outsider can meet at most one in q and at most one in r.
private theorem atMostOne {S : Word → Prop} {p q r : Word → Fin 4}
    (h : Slice S p q r) (bad : ¬Code S q)
    {x y z : Word} (hx : S x) (hy : S y) (hz : S z) (ny : y ≠ x) (nz : z ≠ x)
    (py : p y = p x) (pz : p z = p x) : y = z := by
  apply Classical.byContradiction
  intro ne
  have constantP (w : Word) (hw : S w) : p w = p x := by
    apply Classical.byContradiction
    intro out
    have wy : p w ≠ p y := fun e => out (e.trans py)
    have wz : p w ≠ p z := fun e => out (e.trans pz)
    have nx := (h w hw x hx (fun e => out (congrArg p e))).1.resolve_left out
    have ly := (h w hw y hy (fun e => wy (congrArg p e))).1.resolve_left wy
    have lz := (h w hw z hz (fun e => wz (congrArg p e))).1.resolve_left wz
    have yx := (h y hy x hx ny).2.1 py
    have zx := (h z hz x hx nz).2.1 pz
    have yz := (h y hy z hz ne).2.1 (py.trans pz.symm)
    grind only
  apply bad
  intro u hu v hv same
  apply Classical.byContradiction
  intro uv
  exact ((h u hu v hv uv).2.1 ((constantP u hu).trans (constantP v hv).symm)).1 same

private def tag (a b : Bool) : Fin 4 :=
  if a then (if b then 0 else 1) else (if b then 2 else 3)

private theorem tag_eq : ∀ a b c d, tag a b = tag c d → a = c ∧ b = d := by
  decide +kernel

-- Otherwise use two comparison bits against one fixed member. The four
-- cases are the member itself and one possible neighbor in each direction.
private theorem small {S : Word → Prop} {p q r : Word → Fin 4}
    (h : Slice S p q r) : ∃ f, Code S f := by
  by_cases cp : Code S p
  · exact ⟨p, cp⟩
  by_cases cq : Code S q
  · exact ⟨q, cq⟩
  by_cases cr : Code S r
  · exact ⟨r, cr⟩
  have someWord : ∃ x, S x := by
    apply Classical.byContradiction
    intro empty
    exact cp (fun u hu => False.elim (empty ⟨u, hu⟩))
  obtain ⟨x, hx⟩ := someWord
  have center (y : Word) (hy : S y) (a : p y = p x) (b : q y = q x) : y = x :=
    Classical.byContradiction fun ne => ((h y hy x hx ne).2.1 a).1 b
  let key (y : Word) := tag (decide (p y = p x)) (decide (q y = q x))
  refine ⟨key, ?_⟩
  intro y hy z hz eq
  have flags := tag_eq (decide (p y = p x)) (decide (q y = q x))
    (decide (p z = p x)) (decide (q z = q x)) eq
  have a := decide_eq_decide.mp flags.1
  have b := decide_eq_decide.mp flags.2
  by_cases ny : y = x
  · subst y
    exact (center z hz (a.mp rfl) (b.mp rfl)).symm
  by_cases nz : z = x
  · subst z
    exact center y hy (a.mpr rfl) (b.mpr rfl)
  by_cases py : p y = p x
  · exact atMostOne h cq hx hy hz ny nz py (a.mp py)
  by_cases qy : q y = q x
  · exact atMostOne (rotate h) cr hx hy hz ny nz qy (b.mp qy)
  have ry := ((h y hy x hx ny).1.resolve_left py).resolve_left qy
  have rz := ((h z hz x hx nz).1.resolve_left (fun e => py (a.mpr e))).resolve_left
    (fun e => qy (b.mpr e))
  exact atMostOne (rotate (rotate h)) cp hx hy hz ny nz ry rz

private theorem nodupVia {α β : Type} {l : List α} {f : α → β} (h : l.Nodup)
    (inj : ∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih hl ?_⟩
    · intro mem
      obtain ⟨b, hb, e⟩ := List.mem_map.mp mem
      have ba := inj b (List.mem_cons_of_mem a hb) a List.mem_cons_self e
      exact ha (ba ▸ hb)
    · intro x hx y hy
      exact inj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)

private def pairs : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun a => (List.finRange 4).map fun b => (a, b)

private theorem pairCount : pairs.Nodup ∧ pairs.length = 16 := by decide +kernel

/-- No more than sixteen labels can be omitted, even with independent
    choices for different boxes and no coloring premise. -/
theorem bound (D : List (Fin 4 → Fin 4)) (nd : D.Nodup)
    (ok : ∀ a b : Word, (∀ i, a i ≠ b i) →
      ∃ hit : Word → Prop,
        (∀ w, hit w → Inside a b w ∧ w ∉ D) ∧
        ∀ x y, Inside a b x → Inside a b y → Line x y → (hit x ↔ ¬hit y)) :
    D.length ≤ 16 := by
  let S (a : Fin 4) (x : Word) := x ∈ D ∧ x 0 = a
  have chooseCode (a : Fin 4) : ∃ f, Code (S a) f := by
    refine small (S := S a) (p := fun x => x 1) (q := fun x => x 2) (r := fun x => x 3) ?_
    intro x hx y hy ne
    exact agree ok x y hx.1 hy.1 (hx.2.trans hy.2.symm) ne
  let f (a : Fin 4) := Classical.choose (chooseCode a)
  let key (x : Word) := (x 0, f (x 0) x)
  have good : (D.map key).Nodup := by
    refine nodupVia (f := key) nd ?_
    intro x hx y hy e
    have same : x 0 = y 0 := congrArg Prod.fst e
    have code : f (x 0) x = f (y 0) y := congrArg Prod.snd e
    rw [← same] at code
    exact Classical.choose_spec (chooseCode (x 0)) x ⟨hx, rfl⟩ y ⟨hy, same.symm⟩ code
  have sub : D.map key ⊆ pairs := by
    rintro ⟨a, b⟩ _
    exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
      List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
  have len := good.length_le_of_subset sub
  rw [List.length_map, pairCount.2] at len
  exact len

-- Equality. Use the parity class opposite a paired corner when present.
private def diagonal (z : Fin 4 × Fin 4) : Word :=
  fun i => if i.val < 2 then z.1 else z.2

private def even (t x : Word) : Prop :=
  ((x 0 = t 0 ↔ x 1 = t 1) ↔ (x 2 = t 2 ↔ x 3 = t 3))

private theorem flips {a b t x y : Word} (ht : Inside a b t) (hx : Inside a b x)
    (hy : Inside a b y) (e : Line x y) : even t x ↔ ¬even t y := by
  obtain ⟨i, diff, same⟩ := e
  have changeAt : x i = t i ↔ y i ≠ t i := by
    have ht' := ht i
    have hx' := hx i
    have hy' := hy i
    grind only
  have pos : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold even
  rcases pos with rfl | rfl | rfl | rfl
  · rw [changeAt, same 1 (by decide), same 2 (by decide), same 3 (by decide)]
    grind only
  · rw [same 0 (by decide), changeAt, same 2 (by decide), same 3 (by decide)]
    grind only
  · rw [same 0 (by decide), same 1 (by decide), changeAt, same 3 (by decide)]
    grind only
  · rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), changeAt]
    grind only

/-- The paired words (a,a,b,b) attain the bound, with safe selections. -/
theorem attained : ∃ D : List Word, D.Nodup ∧ Admits D ∧ D.length = 16 := by
  let D := pairs.map diagonal
  refine ⟨D, ?_, ?_, ?_⟩
  · refine nodupVia (f := diagonal) pairCount.1 ?_
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    have ac : a = c := congrFun e 0
    have bd : b = d := congrFun e 2
    rw [ac, bd]
  · have paired (x : Word) (h : x ∈ D) : x 0 = x 1 ∧ x 2 = x 3 := by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp (show x ∈ pairs.map diagonal from h)
      exact ⟨rfl, rfl⟩
    intro a b _
    have origin : ∃ t, Inside a b t ∧ ∀ x, Inside a b x → x ∈ D → even t x := by
      by_cases present : ∃ x, Inside a b x ∧ x ∈ D
      · obtain ⟨t, ht, dt⟩ := present
        refine ⟨t, ht, ?_⟩
        intro x _ dx
        unfold even
        rw [(paired t dt).1, (paired t dt).2, (paired x dx).1, (paired x dx).2]
        exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      · exact ⟨a, fun _ => Or.inl rfl, fun x hx dx => False.elim (present ⟨x,hx,dx⟩)⟩
    obtain ⟨t, ht, avoid⟩ := origin
    refine ⟨fun x => Inside a b x ∧ ¬even t x, ?_, ?_⟩
    · exact fun x h => ⟨h.1, fun dx => h.2 (avoid x h.1 dx)⟩
    · intro x y hx hy e
      have h := flips ht hx hy e
      change (Inside a b x ∧ ¬even t x) ↔ ¬(Inside a b y ∧ ¬even t y)
      grind only
  · change (pairs.map diagonal).length = 16
    rw [List.length_map, pairCount.2]

end WatsonStars
