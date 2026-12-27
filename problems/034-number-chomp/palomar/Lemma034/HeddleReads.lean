module

public import Lemma034.HeddleLabels

@[expose] public section

namespace Chomp.Loom.Heddle
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {D : Grid Z} {J i j k t x y : Nat} {u : Cell → Nat} {f : Nat → Nat}
variable {c d : Cell} {r : Chomp.Loom.Row}

variable {R : List Nat}

theorem catalogue : ports = (List.range 19).map fixed ++ tags.map (fun i => [i]) := by
  rfl

theorem menu : R∈ports ↔ (∃ j, j<19 ∧ fixed j=R) ∨ (∃ i∈tags, [i]=R) := by
  rw [catalogue]
  simp only [List.mem_append,List.mem_map,List.mem_range]

theorem untagged (v : R∈ports) : meets tags R ∨ R=[9] ∨ R=[10] :=
  (show ∀ L∈ports, meets tags L ∨ L=[9] ∨ L=[10] by decide) R v

theorem source (a : i∈tags) : ∃ j, j<19 ∧ kind i ∈ fixed j := by
  have z := (show ∀ i∈tags, i∈fixed 2 ∨ i∈fixed 3 by decide) i a
  rw [kind,ite_eq_left (small a)]
  exact z.elim (fun e => ⟨2,by decide,e⟩) (fun e => ⟨3,by decide,e⟩)

theorem kind_tag (a : i∈tags) : kind i=i := ite_eq_left (small a)
theorem kind_col (i : Nat) : kind (10+i)=9 := by
  rw [kind,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem panel_in (b : Bool) : panel b ∈ ports := by
  cases b
  · exact menu.mpr (.inl ⟨2,by decide,rfl⟩)
  exact menu.mpr (.inl ⟨3,by decide,rfl⟩)

variable (h : Readout D J u f)
include h

theorem scan (a : D.good c) (m : ∀ i, D.entry c i ↔ kind i∈R) :
    reads (D.rows u) (D.cols f) (aux f) f (u c) R := by
  refine ⟨⟨c,a,rfl⟩,?_,?_,?_⟩
  · intro i b
    rw [h.hit _ _ a (loc b),m,kind_tag b]
  · rintro _ ⟨i,b,rfl⟩
    rw [h.hit _ _ a (below_col b),m,kind_col]
  intro i e
  change i=f 9 at e
  rw [e,h.hit _ _ a below,m]
  exact Iff.rfl

theorem scan_leaf (a : D.good c) (l : leaf c t) (b : t∈tags) :
    reads (D.rows u) (D.cols f) (aux f) f (u c) [t] := by
  apply scan h a
  intro i
  rw [(leaf_info a l).2 i,List.mem_singleton]
  have := small b
  unfold kind
  split
  · exact Iff.rfl
  split <;> omega

theorem supply (v : R∈ports) : ∃ p, reads (D.rows u) (D.cols f) (aux f) f p R := by
  rcases menu.mp v with ⟨j,b,rfl⟩|⟨i,b,rfl⟩
  · exact ⟨_,scan (c:=.raw (.port j false)) h b (fun _ => Iff.rfl)⟩
  obtain ⟨j,d,y⟩ := source b
  have g : D.good (.comp (.port j false) i) := ⟨d,loc b,y⟩
  exact ⟨_,scan_leaf h g rfl b⟩

theorem classify (v : D.rows u x) :
    D.vars u x ∨ extras D u x ∨ ∃ R∈ports, reads (D.rows u) (D.cols f) (aux f) f x R := by
  obtain ⟨c,g,rfl⟩ := v
  have single (t : Nat) (b : leaf c t) : extras D u (u c) ∨
      ∃ R∈ports, reads (D.rows u) (D.cols f) (aux f) f (u c) R := by
    by_cases a : t<9
    · have k := tag_iff.mpr a
      exact .inr ⟨[t],menu.mpr (.inr ⟨t,k,rfl⟩),scan_leaf h g b k⟩
    exact .inl ⟨c,g,⟨t,by omega,b⟩,rfl⟩
  cases c with
  | comp r t | dot t => exact .inr (single t rfl)
  | raw r =>
    cases r with
    | act i => exact .inl ⟨i,g,rfl⟩
    | pad =>
      refine .inr (.inr ⟨[10],by decide,scan h g ?_⟩)
      intro i
      change i=9 ↔ kind i∈[10]
      rw [List.mem_singleton]
      unfold kind
      split
      · omega
      split <;> omega
    | port j b =>
      exact .inr (.inr ⟨fixed j,menu.mpr (.inl ⟨j,g,rfl⟩),scan h g (fun _ => Iff.rfl)⟩)
    | strip v s l =>
      exact .inr (.inr ⟨panel v.b,panel_in v.b,scan h g (fun _ => Iff.rfl)⟩)

theorem active (a : D.vars u x) : D.rows u x ∧ ¬reaches (D.rows u) (see f tags) x ∧
    ¬reaches (D.rows u) (aux f) x := by
  obtain ⟨i,b,rfl⟩ := a
  have g : D.good (.raw (.act i)) := b
  refine ⟨⟨_,g,rfl⟩,?_,?_⟩
  · rintro ⟨_,⟨j,k,rfl⟩,e⟩
    have := ((h.hit _ _ g (loc k)).mp e).1
    have := small k
    omega
  rintro ⟨j,e,k⟩
  change j=f 9 at e
  rw [e] at k
  have : 10≤9 := ((h.hit _ _ g below).mp k).1
  omega

theorem extra_info (a : extras D u x) :
    D.rows u x ∧ ¬D.vars u x ∧ ¬reaches (D.rows u) (see f tags) x ∧
      simple (D.rows u) (D.tops f) x := by
  obtain ⟨c,g,⟨t,b,l⟩,rfl⟩ := a
  have ev := (leaf_info g l).2
  refine ⟨⟨_,g,rfl⟩,?_,?_,?_⟩
  · rintro ⟨i,w,e⟩
    have eq := h.key c (.raw (.act i)) g w e
    rw [eq] at l
    exact l
  · rintro ⟨_,⟨j,k,rfl⟩,e⟩
    have := (ev j).mp ((h.hit _ _ g (loc k)).mp e)
    have := small k
    omega
  rintro _ _ ⟨i,d,rfl⟩ ⟨j,k,rfl⟩ y z
  exact congrArg f (((ev i).mp ((h.hit _ _ g d).mp y)).trans
    ((ev j).mp ((h.hit _ _ g k).mp z)).symm)

end Chomp.Loom.Heddle
