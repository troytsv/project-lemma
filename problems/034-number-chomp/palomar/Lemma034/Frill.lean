module

public import Lemma034.Loom

@[expose] public section

namespace Chomp.Loom.Frill
open Circuit Band
variable {Z : Chain.Net} {D : Grid Z} {J : Nat} {u : Cell → Nat} {f : Nat → Nat}

private def side (b : Bool) : List Nat := if b then west else east

private theorem short : ∀ b, ∀ i ∈ side b, i<9 := by decide

private theorem index {i : Nat} {b : Bool} (a : i ∈ side b) : i<D.length := by
  have := short b i a
  unfold Grid.length
  omega

private theorem bound (i : Nat) : kind i ∈ List.range 11 := by
  rw [List.mem_range]
  unfold kind
  split <;> try split
  all_goals omega

private theorem named (b : Bool) (i : Nat) : kind i ∈ side b ↔ i ∈ side b := by
  by_cases a : i < 9
  · simp [kind,a]
  have low : 9 ≤ kind i := by
    unfold kind
    split <;> try split
    all_goals omega
  exact ⟨fun e => False.elim (Nat.not_lt.mpr low (short b _ e)),
         fun e => False.elim (a (short b _ e))⟩

private theorem image (h : Readout D J u f) (b : Bool) {i : Nat} (a : i<D.length) :
    misses f b (f i) ↔ kind i ∈ side b := by
  rw [named]
  constructor
  · rintro ⟨j,m,e⟩
    have eq := h.tab j i (index (b:=b) m) a e
    exact eq ▸ (show j ∈ side b from m)
  · intro m
    exact ⟨i,m,rfl⟩

private theorem complement :
    ∀ b, ∀ i ∈ List.range 11, i ∉ panel b ↔ i ∈ side b := by decide

private theorem disjoint : ∀ b, ∀ i ∈ side b, i ∉ side (!b) := by decide

private theorem flushPorts :
    ∀ j ∈ [13,14,15,16,17,18], ∃ b, ∀ i ∈ side b, i ∈ fixed j := by decide

private theorem atWing {b : Bool} {p : Nat} (a : D.wing u b p) : D.rows u p := by
  obtain ⟨w,s,l,v,_,rfl⟩ := a
  exact ⟨.raw (.strip w s l),v,rfl⟩

private theorem absent (h : Readout D J u f) {b : Bool} {p : Nat} (a : D.wing u b p)
    {x : Nat} (t : D.tops f x) : ¬hits (D.rows u) p x ↔ misses f b x := by
  obtain ⟨w,s,l,v,rfl,rfl⟩ := a
  obtain ⟨i,hi,rfl⟩ := t
  rw [h.hit (.raw (.strip w s l)) i v hi, image h w.b hi]
  exact complement w.b (kind i) (bound i)

theorem parts (h : Readout D J u f) :
    Screen.Parts (D.rows u) (D.tops f) (D.team u) (u (.raw last)) (D.wing u) (misses f) := by
  have split : ∀ b x, misses f b x → ¬misses f (!b) x := by
    rintro b x ⟨i,a,rfl⟩ ⟨j,c,e⟩
    have eq := h.tab j i (index (b:=!b) c) (index (b:=b) a) e
    subst j
    exact disjoint b i a c
  refine ⟨split,?_,fun _ _ a => atWing a,fun _ _ a _ t => absent h a t,
          .inr ⟨18,true,by decide,by decide,rfl⟩,?_,?_⟩
  · intro b
    have v : D.okay ⟨b,0,0⟩ := by
      change 0<5 ∧ 0<D.copies
      refine ⟨by decide,?_⟩
      unfold Grid.copies
      omega
    exact ⟨_,⟨b,0,0⟩,false,false,v,rfl,rfl⟩
  · rintro p (⟨b,a⟩|⟨j,c,_,v,rfl⟩)
    · exact atWing a
    · exact ⟨.raw (.port j c),v,rfl⟩
  · rintro p (⟨b,a⟩|⟨j,c,lo,hi,rfl⟩)
    · refine ⟨!b,?_⟩
      intro i t m
      exact Classical.byContradiction fun e => split b i ((absent h a t).mp e) m
    · obtain ⟨b,v⟩ := flushPorts j (by simp; omega)
      refine ⟨b,?_⟩
      rintro _ ⟨i,hi',rfl⟩ m
      exact (h.hit (.raw (.port j c)) i hi hi').mpr (v _ ((image h b hi').mp m))

theorem subset : ∀ x, guard u x → D.team u x := by
  rintro _ ⟨j,a,rfl⟩
  unfold stopper at a
  exact .inr ⟨j,false,by omega,by omega,rfl⟩

/- Every occupied cell lies on one panel. The two panels together span the targets. -/
private theorem spanPanels : ∀ i ∈ List.range 11, ∃ b, i ∈ panel b := by decide

private theorem joinPorts :
    ∀ j ∈ List.range 19, ∃ b, ∀ i ∈ fixed j, i ∈ panel b := by decide

private theorem same {i j : Nat} (e : i=j) :
    ∃ b, kind i ∈ panel b ∧ kind j ∈ panel b := by
  subst j
  obtain ⟨b,a⟩ := spanPanels _ (bound i)
  exact ⟨b,a,a⟩

private theorem together {i j : Nat} {c : Cell}
    (a : D.good c) (x : D.entry c i) (y : D.entry c j) :
    ∃ b, kind i ∈ panel b ∧ kind j ∈ panel b := by
  cases c with
  | comp _ _ | dot _ => exact same (Eq.trans x (Eq.symm y))
  | raw r =>
    cases r with
    | pad => exact same (Eq.trans x (Eq.symm y))
    | act k =>
      have high (s : Nat) (l : 10≤s) : kind s = 9 := by
        simp [kind,show ¬s<9 by omega,show s≠9 by omega]
      rw [high i x.1,high j y.1]
      exact ⟨false,by decide,by decide⟩
    | strip w _ _ => exact ⟨w.b,x,y⟩
    | port k _ =>
      obtain ⟨b,v⟩ := joinPorts k (List.mem_range.mpr a)
      exact ⟨b,v _ x,v _ y⟩

private theorem escape : ∀ b, ∀ i ∈ panel b, ∀ j ∈ panel b,
    ∃ k ∈ [13,14,16,18], i ∉ fixed k ∧ j ∉ fixed k := by decide

theorem covers (h : Readout D J u f) :
    Screen.covers (D.rows u) (D.tops f) (guard u) := by
  rintro _ _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ⟨c,a,rfl⟩ x y
  obtain ⟨b,r,s⟩ := together a ((h.hit c i a hi).mp x) ((h.hit c j a hj).mp y)
  obtain ⟨k,v,m,n⟩ := escape b _ r _ s
  have st : stopper k := by simpa [stopper] using v
  have ok : D.good (.raw (.port k false)) := by
    change k<19
    unfold stopper at st
    omega
  exact ⟨_,⟨k,st,rfl⟩,fun e => m ((h.hit _ i ok hi).mp e),
                       fun e => n ((h.hit _ j ok hj).mp e)⟩

theorem reached (h : Readout D J u f) :
    ∀ t, D.tops f t → ∃ p, D.rows u p ∧ hits (D.rows u) p t := by
  rintro _ ⟨i,a,rfl⟩
  obtain ⟨b,v⟩ := spanPanels _ (bound i)
  let c := Cell.raw (.port (if b then 3 else 2) false)
  have ok : D.good c := by
    change (if b then 3 else 2) < 19
    split <;> decide
  exact ⟨_,⟨c,ok,rfl⟩,(h.hit c i ok a).mpr (by cases b <;> exact v)⟩

end Chomp.Loom.Frill
