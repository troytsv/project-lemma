import Play

namespace Interval.Strand

variable {a c x y s t : Nat} {P Q T C : Board} {J : Mark}
def only (C Q : Board) : Board := fun x => Q x ∧ C x
def intact (T Q : Board) := ∀ t, T t → (Q t ↔ Q (t+1))

/-- T lists the left ends of consecutive pairs. An attack on a pair need
not preserve other pairs. Only the union of the two deletions must do so. -/
structure Weave (a c : Nat) (J : Mark) (P C T : Board) : Prop where
  big : 2≤a
  cover : ∀ x, P x → C x ∨ ∃ t, T t ∧ (x=t ∨ x=t+1)
  pairs : intact T P
  flag : ∀ Q : Board, (∀ x, Q x → P x) → (J Q ↔ J (only C Q))
  touch : ∀ x, C x → ∀ t, T t → (D a c x t ↔ D a c x (t+1))
  keep : ∀ x, C x → ∀ t, T t → ¬ D a c t x ∧ ¬ D a c (t+1) x
  lands : ∀ s, T s → ∀ t, T t →
    (D a c s t ∨ D a c (s+1) t ↔ D a c s (t+1) ∨ D a c (s+1) (t+1))

theorem cutOnly (a c x : Nat) (C Q : Board) :
    only C (cut a c Q x) = cut a c (only C Q) x := by
  funext j
  apply propext
  simp only [only, cut]
  exact ⟨fun ⟨⟨q,d⟩,e⟩ => ⟨⟨q,e⟩,d⟩, fun ⟨⟨q,e⟩,d⟩ => ⟨⟨q,d⟩,e⟩⟩

theorem Weave.step (w : Weave a c J P C T) (u : intact T Q) (e : C x) :
    intact T (cut a c Q x) := fun t g => and_congr (u t g) (not_congr (w.touch x e t g))

theorem Weave.leap (w : Weave a c J P C T) (u : intact T Q) (g : T s) :
    intact T (duo a c Q s (s+1)) ∧ only C (duo a c Q s (s+1)) = only C Q := by
  constructor
  · intro t r
    have h := w.lands s g t r
    exact ⟨fun ⟨⟨q,f⟩,b⟩ =>
        ⟨⟨(u _ r).mp q,fun d => (h.mpr (.inl d)).elim f b⟩,fun d => (h.mpr (.inr d)).elim f b⟩,
      fun ⟨⟨q,f⟩,b⟩ =>
        ⟨⟨(u _ r).mpr q,fun d => (h.mp (.inl d)).elim f b⟩,fun d => (h.mp (.inr d)).elim f b⟩⟩
  funext j
  apply propext
  exact ⟨fun ⟨⟨⟨q,_⟩,_⟩,e⟩ => ⟨q,e⟩,
    fun ⟨q,e⟩ => ⟨⟨⟨q,(w.keep j e s g).1⟩,(w.keep j e s g).2⟩,e⟩⟩

theorem Weave.erase (w : Weave a c J P C T) (b : bounded P) :
    Loss a c J P ↔ Loss a c J (only C P) := by
  obtain ⟨n,v⟩ := b
  suffices h : ∀ Q : Board, (∀ j, Q j → P j) → intact T Q →
      (Loss a c J Q ↔ Loss a c J (only C Q)) from h P (fun _ p => p) w.pairs
  intro Q sub u
  induction h : count Q n using Nat.strongRecOn generalizing Q with
  | ind k ih =>
    have spr : ∀ x, Q x → C x →
        (Loss a c J (cut a c Q x) ↔ Loss a c J (cut a c (only C Q) x)) := by
      intro x p e
      rw [←cutOnly]
      have dec : count (cut a c Q x) n < count Q n :=
        size_down (fun _ z => z.1) p (fun z => z.2 (.inl rfl)) n (v x (sub x p))
      exact ih _ (h ▸ dec) (cut a c Q x)
        (fun _ f => sub _ f.1) (w.step u e) rfl
    constructor
    · intro l
      obtain ⟨f,g⟩ := recursion.mp l
      refine recursion.mpr ⟨fun z => f ((w.flag Q sub).mpr z),?_⟩
      rintro ⟨x,⟨p,e⟩,z⟩
      exact g ⟨x,p,(spr _ p e).mpr z⟩
    intro l
    obtain ⟨f,g⟩ := recursion.mp l
    refine .all (fun z => f ((w.flag Q sub).mp z)) ?_
    intro x p
    rcases w.cover x (sub x p) with e|⟨s,r,eq⟩
    · exact (total (cutBound a c x Q)).resolve_right fun z => g ⟨x,⟨p,e⟩,(spr _ p e).mp z⟩
    have ps : Q s := by rcases eq with rfl|rfl; exact p;exact (u _ r).mpr p
    have pt := (u _ r).mp ps
    obtain ⟨ok,same⟩ := w.leap u r
    have red : count (duo a c Q s (s+1)) n < count Q n :=
      size_down (fun _ z => z.1.1) ps (fun z => z.1.2 (.inl rfl)) n (v s (sub s ps))
    have dl := (ih _ (h ▸ red) (duo a c Q s (s+1)) (fun _ z => sub _ z.1.1) ok rfl).mpr (same.symm ▸ l)
    have := w.big
    rcases eq with rfl|rfl
    · exact .pick (x:=x+1) ⟨pt,by unfold D; omega⟩ dl
    have ex : duo a c Q s (s+1) = duo a c Q (s+1) s := by
      funext j; apply propext
      exact ⟨fun ⟨⟨q,d⟩,e⟩ => ⟨⟨q,e⟩,d⟩, fun ⟨⟨q,e⟩,d⟩ => ⟨⟨q,d⟩,e⟩⟩
    exact .pick (x:=s) ⟨ps,by unfold D; omega⟩ (show Loss a c J (duo a c Q (s+1) s) from ex ▸ dl)

#print axioms Weave.erase
end Interval.Strand
