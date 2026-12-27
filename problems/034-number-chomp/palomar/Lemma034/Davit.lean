module

public import Lemma034.WarpPlant
public import Lemma034.Frill

@[expose] public section

namespace Chomp.Loom.Davit
variable {Z : Chain.Net} {D : Grid Z} {S : Script D} {i j x y : Nat}

/- A reader indexed by physical labels only needs prescribed values on the
   image of the relevant chart. -/
private theorem readers (P : Nat → Prop) (f : Nat → Nat) (v : Nat → Nat → Int)
    (inj : ∀ i j, P i → P j → f i=f j → i=j) :
    ∃ L : Nat → Nat → Int, ∀ i, P i → L (f i)=v i := by
  classical
  refine ⟨fun x => if h : ∃ i, P i ∧ f i=x then v (Classical.choose h) else fun _ => 0,?_⟩
  intro i g
  have a : ∃ k, P k ∧ f k=f i := ⟨i,g,rfl⟩
  have b := Classical.choose_spec a
  simp only [dite_eq_left a,inj _ _ b.1 g b.2]

theorem faithful (S : Script D) (F : Lamp) : Screen.faithful S.E (S.read F) := by
  intro x y z a b r hx hy hz ha hb hr e
  have triple {x y z : Nat} (u : S.E x) (v : S.E y) (w : S.E z) :=
    ((Script.rowSpell u F).append (Script.rowSpell v F)).append (Script.rowSpell w F)
  exact (triple hx hy hz).near (triple ha hb hr) (by decide) (by omega) (by omega)

private theorem pair (u : S.E x) (v : S.E y) (a : i<D.length) (e : x+y=S.top i)
    (F : Lamp) : S.read F x+S.read F y=F (.mid i)+F (.mid i) :=
  ((Script.rowSpell u F).append (Script.rowSpell v F)).near (S.topSpell a F)
    (by decide) (by omega) (by omega)

private abbrev port (j : Nat) := Row.port j false

private theorem valid (a : stopper j) : D.good (.raw (port j)) := by
  change j<19
  unfold stopper at a
  omega

private theorem off {r : Row} (e : r≠port j) : pin (port j) (.base (bare r))=0 := by
  have h : bare r≠bare (port j) := by
    cases r <;> simp [bare,port] at e ⊢
    exact e
  simp [pin,h]

/- Each cell can use at most one of the four stopper coordinates. -/
private theorem support (c : Cell) :
    ∃ k, ∀ j, j≠k → score (pin (port j)) c=0 := by
  have aux (r : Row) : ∃ k, ∀ j, j≠k → pin (port j) (.base (bare r))=0 := by
    let num : Row → Nat := fun r => match r with | .port k _ => k | _ => 0
    exact ⟨num r,fun j n => off (fun e => n (congrArg num e.symm))⟩
  cases c with
  | raw r => exact aux r
  | comp r i =>
    obtain ⟨k,h⟩ := aux r
    refine ⟨k,fun j n => ?_⟩
    rw [score,h j n]
    rfl
  | dot _ => exact ⟨0,fun _ _ => rfl⟩

private theorem spare (x y z : Nat) : ∃ j, stopper j ∧ j≠x ∧ j≠y ∧ j≠z := by
  apply Classical.byContradiction
  intro no
  have h (j : Nat) (g : stopper j) : j=x ∨ j=y ∨ j=z := by
    by_cases a : j=x
    · exact .inl a
    by_cases b : j=y
    · exact .inr (.inl b)
    exact .inr (.inr (Classical.byContradiction fun c => no ⟨j,g,a,b,c⟩))
  have := h 13 (by simp [stopper])
  have := h 14 (by simp [stopper])
  have := h 16 (by simp [stopper])
  have := h 18 (by simp [stopper])
  omega

private theorem sign (j : Nat) (c : Cell) :
    (0<score (pin (port j)) c → c=.raw (port j)) ∧
    (score (pin (port j)) c<0 → ∃ i, c=.comp (port j) i) := by
  cases c with
  | raw r =>
    by_cases e : r=port j
    · simp [e,score,pin]
    rw [score,off e]
    simp
  | comp r i =>
    by_cases e : r=port j
    · simp [e,score,pin]
    rw [score,off e]
    simp [pin]
  | dot i => simp [score,pin]

theorem guards (S : Script D) : ∃ L, Screen.Guards S.E S.T S.V L := by
  obtain ⟨L,l⟩ := readers stopper (fun j => S.atCell (.raw (port j)))
    (fun j => S.read (pin (port j))) (by
      intro i j a b eq
      have e := S.view.key _ _ (valid a) (valid b) eq
      simpa [port] using e)
  refine ⟨L,?_,Frill.covers S.view,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨j,a,rfl⟩
    exact ⟨_,valid a,rfl⟩
  · rintro _ _ _ ⟨c,g,rfl⟩ ⟨d,h,rfl⟩ ⟨e,t,rfl⟩
    obtain ⟨x,u⟩ := support c
    obtain ⟨y,v⟩ := support d
    obtain ⟨z,w⟩ := support e
    obtain ⟨j,a,b,p,q⟩ := spare x y z
    refine ⟨_,⟨j,a,rfl⟩,?_⟩
    rw [l j a,S.cellRead g,S.cellRead h,S.cellRead t]
    exact ⟨u j b,v j p,w j q⟩
  · rintro _ ⟨j,a,rfl⟩
    rw [l j a]
    exact faithful S _
  · rintro _ ⟨j,a,rfl⟩
    rw [l j a,S.cellRead (valid a)]
    simp [score,pin]
  · rintro _ _ ⟨j,a,rfl⟩ ⟨c,g,rfl⟩
    rw [l j a,S.cellRead g]
    exact fun h => congrArg S.atCell ((sign j c).1 h)
  · rintro _ _ ⟨j,a,rfl⟩ ⟨c,g,rfl⟩
    rw [l j a,S.cellRead g]
    intro h
    obtain ⟨i,rfl⟩ := (sign j c).2 h
    have := S.topBound (i:=i) g.2.1
    have := S.rawBound (r₁:=port j) g.1
    have le : S.raw (port j)≤S.top i := by omega
    exact ⟨i,g.2.1,Nat.add_sub_of_le le⟩
  · rintro _ x y ⟨j,a,rfl⟩ u v ⟨i,b,e⟩
    rw [l j a,pair u v b e]
    rfl

private theorem trace (i : Nat) (c : Cell) :
    (0≤score (dash i) c ∧ score (dash i) c≤2) ∧
    (score (dash i) c=2 → ∃ r, c=.comp r i) := by
  cases c with
  | raw _ => simp [score,dash]
  | comp r j | dot j => by_cases e : i=j <;> simp [score,dash,e]

theorem traces (S : Script D) : ∃ H idc, Screen.Traces S.E S.T S.V H idc := by
  obtain ⟨H,h⟩ := readers (fun i => i<D.length) S.top (fun i => S.read (dash i)) S.view.tab
  refine ⟨H,fun t => t+1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j p _ _ _ e a
    exact (Nat.succ.inj e) ▸ a
  · intro i j _ _ e
    exact False.elim (Nat.succ_ne_zero i e)
  · rintro _ ⟨i,a,rfl⟩
    rw [h i a]
    exact faithful S _
  · rintro _ _ ⟨i,a,rfl⟩ ⟨c,g,rfl⟩
    rw [h i a,S.cellRead g]
    exact (trace i c).1
  · rintro _ x y ⟨i,a,rfl⟩ u v e
    rw [h i a,pair u v a e]
    simp [dash]
  · rintro _ x y ⟨i,a,rfl⟩ u v ⟨j,b,e⟩ n
    have ne : i≠j := by
      rintro rfl
      exact n (congrArg (fun t => t+1) e)
    rw [h i a,pair u v b e]
    simp [dash,ne]
  · rintro _ _ ⟨i,a,rfl⟩ ⟨c,g,rfl⟩ _
    rw [h i a,S.cellRead g]
    intro e
    obtain ⟨r,rfl⟩ := (trace i c).2 e
    exact (S.view.hit _ _ g a).mpr rfl
  · rintro _ _ _ ⟨i,a,rfl⟩ ⟨j,b,rfl⟩ ⟨c,g,rfl⟩
    rw [h i a,h j b,S.cellRead g,S.cellRead g]
    intro e d
    obtain ⟨r,u⟩ := (trace i c).2 e
    obtain ⟨s,v⟩ := (trace j c).2 d
    rw [(Cell.comp.inj (u.symm.trans v)).2]

end Chomp.Loom.Davit
