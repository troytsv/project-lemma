module

public import Init

@[expose] public section

namespace ThinWrap

abbrev V := Int × Int

def cell (w : Int) (p : V) : Prop :=
  0 ≤ p.1 ∧ p.1 < w+2 ∧ 0 ≤ p.2 ∧ p.2 < w ∧ (p.1+p.2)%2=1

def diag (p q : V) : Prop :=
  (p.1+1=q.1 ∨ q.1+1=p.1) ∧ (p.2+1=q.2 ∨ q.2+1=p.2)

theorem diag.flip {p q : V} (e : diag p q) : diag q p :=
  ⟨e.1.symm, e.2.symm⟩

structure Path (A : V → Prop) (s t : V) (E : V → V → Prop) : Prop where
  left : A s
  right : A t
  symm : ∀ {p q}, E p q → E q p
  valid : ∀ {p q}, E p q → A p ∧ A q ∧ diag p q
  one : ∀ {p}, A p → (p=s ∨ p=t) → ∃ u, ∀ q, E p q ↔ q=u
  two : ∀ {p}, A p → p≠s → p≠t → ∃ u v, u≠v ∧ ∀ q, E p q ↔ q=u ∨ q=v
  connected : ∀ P : V → Prop, (∀ p q, E p q → P p → P q) → P s → ∀ p, A p → P p

namespace Peel

-- A directed version permits isolated vertices during the recursion.
structure Trace (A : V → Prop) (s t : V) (E : V → V → Prop) : Prop where
  left : A s
  right : A t
  valid : ∀ {p q}, E p q → A p ∧ A q ∧ diag p q
  anti : ∀ {p q}, E p q → ¬ E q p
  first : ∀ {p}, ¬ E p s
  last : ∀ {p}, ¬ E t p
  next : ∀ {p}, A p → p≠t → ∃ u, ∀ q, E p q ↔ q=u
  prev : ∀ {p}, A p → p≠s → ∃ u, ∀ q, E q p ↔ q=u
  constant : ∀ P : V → Prop, (∀ p q, E p q → (P p ↔ P q)) →
    ∀ p, A p → (P p ↔ P s)

def Rope (A : V → Prop) (s t : V) : Prop := ∃ E, Trace A s t E

variable {A B : V → Prop} {s t u v : V}

theorem Rope.same (h : Rope A s t) (equiv : ∀ p, A p ↔ B p)
    (left : s = u) (right : t = v) : Rope B u v := by
  have eq : A = B := funext fun p => propext (equiv p)
  rw [← eq, ← left, ← right]
  exact h

theorem point (p : V) : Rope (fun q => q=p) p p := by
  refine ⟨fun _ _ => False, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => False.elim h
  · exact fun h => False.elim h
  · exact fun h => h
  · exact fun h => h
  · exact fun eq ne => False.elim (ne eq)
  · exact fun eq ne => False.elim (ne eq)
  · intro P _ q eq
    exact iff_of_eq (congrArg P eq)

theorem Rope.reverse (h : Rope A s t) : Rope A t s := by
  obtain ⟨E,e⟩ := h
  refine ⟨fun p q => E q p, e.right, e.left, ?_, ?_, e.last, e.first,
    e.prev, e.next, ?_⟩
  · intro p q pq
    obtain ⟨hq,hp,d⟩ := e.valid pq
    exact ⟨hp,hq,d.flip⟩
  · intro p q pq
    exact e.anti pq
  · intro P step p hp
    have hP := e.constant P (fun x y xy => (step y x xy).symm)
    exact (hP p hp).trans (hP t e.right).symm

-- Only the old terminal and the new initial vertex gain an incidence.
theorem Rope.join (ha : Rope A s t) (hb : Rope B u v)
    (apart : ∀ p, A p → B p → False) (cross : diag t u) :
    Rope (fun p => A p ∨ B p) s v := by
  obtain ⟨E,e⟩ := ha
  obtain ⟨D,d⟩ := hb
  refine ⟨fun p q => E p q ∨ D p q ∨ p=t ∧ q=u, Or.inl e.left, Or.inr d.right,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q edge
    rcases edge with edge | edge | ⟨rfl,rfl⟩
    · obtain ⟨hp,hq,step⟩ := e.valid edge
      exact ⟨Or.inl hp, Or.inl hq, step⟩
    · obtain ⟨hp,hq,step⟩ := d.valid edge
      exact ⟨Or.inr hp, Or.inr hq, step⟩
    · exact ⟨Or.inl e.right, Or.inr d.left, cross⟩
  · intro p q pq qp
    rcases pq with a | a | ⟨rfl,rfl⟩
    · rcases qp with b | b | ⟨rfl,rfl⟩
      · exact e.anti a b
      · exact apart _ (e.valid a).1 (d.valid b).2.1
      · exact apart _ (e.valid a).1 d.left
    · rcases qp with b | b | ⟨rfl,rfl⟩
      · exact apart _ (e.valid b).1 (d.valid a).2.1
      · exact d.anti a b
      · exact apart _ e.right (d.valid a).2.1
    · rcases qp with b | b | ⟨b,_⟩
      · exact apart _ (e.valid b).1 d.left
      · exact apart _ e.right (d.valid b).2.1
      · exact apart _ (b.symm ▸ e.right) d.left
  · intro p edge
    rcases edge with edge | edge | ⟨_,b⟩
    · exact e.first edge
    · exact apart _ e.left (d.valid edge).2.1
    · exact apart _ e.left (b.symm ▸ d.left)
  · intro p edge
    rcases edge with edge | edge | ⟨b,_⟩
    · exact apart _ (e.valid edge).1 d.right
    · exact d.last edge
    · exact apart _ (b.symm ▸ e.right) d.right
  · intro p hp nv
    rcases hp with hp | hp
    · by_cases eq : p=t
      · subst p
        refine ⟨u, fun q => ⟨?_, fun h => Or.inr (Or.inr ⟨rfl,h⟩)⟩⟩
        intro edge
        rcases edge with edge | edge | edge
        · exact False.elim (e.last edge)
        · exact False.elim (apart _ hp (d.valid edge).1)
        · exact edge.2
      · obtain ⟨x,hx⟩ := e.next hp eq
        refine ⟨x, fun q => ⟨?_, fun h => Or.inl ((hx q).mpr h)⟩⟩
        intro edge
        rcases edge with edge | edge | edge
        · exact (hx q).mp edge
        · exact False.elim (apart _ hp (d.valid edge).1)
        · exact False.elim (eq edge.1)
    · obtain ⟨x,hx⟩ := d.next hp nv
      refine ⟨x, fun q => ⟨?_, fun h => Or.inr (Or.inl ((hx q).mpr h))⟩⟩
      intro edge
      rcases edge with edge | edge | ⟨eq,_⟩
      · exact False.elim (apart _ (e.valid edge).1 hp)
      · exact (hx q).mp edge
      · exact False.elim (apart _ (eq.symm ▸ e.right) hp)
  · intro p hp ns
    rcases hp with hp | hp
    · obtain ⟨x,hx⟩ := e.prev hp ns
      refine ⟨x, fun q => ⟨?_, fun h => Or.inl ((hx q).mpr h)⟩⟩
      intro edge
      rcases edge with edge | edge | ⟨_,eq⟩
      · exact (hx q).mp edge
      · exact False.elim (apart _ hp (d.valid edge).2.1)
      · exact False.elim (apart _ hp (eq.symm ▸ d.left))
    · by_cases eq : p=u
      · subst p
        refine ⟨t, fun q => ⟨?_, fun h => Or.inr (Or.inr ⟨h,rfl⟩)⟩⟩
        intro edge
        rcases edge with edge | edge | edge
        · exact False.elim (apart _ (e.valid edge).2.1 hp)
        · exact False.elim (d.first edge)
        · exact edge.1
      · obtain ⟨x,hx⟩ := d.prev hp eq
        refine ⟨x, fun q => ⟨?_, fun h => Or.inr (Or.inl ((hx q).mpr h))⟩⟩
        intro edge
        rcases edge with edge | edge | edge
        · exact False.elim (apart _ (e.valid edge).2.1 hp)
        · exact (hx q).mp edge
        · exact False.elim (eq edge.2)
  · intro P step p hp
    have onA := e.constant P (fun i j a => step i j (Or.inl a))
    have onB := d.constant P (fun i j a => step i j (Or.inr (Or.inl a)))
    have tu := step t u (Or.inr (Or.inr ⟨rfl,rfl⟩))
    rcases hp with hp | hp
    · exact onA p hp
    · exact (onB p hp).trans (tu.symm.trans (onA t e.right))

theorem Rope.path (h : Rope A s t) (distinct : s≠t) : ∃ E, Path A s t E := by
  obtain ⟨E,e⟩ := h
  refine ⟨fun p q => E p q ∨ E q p, e.left, e.right, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q pq
    exact pq.symm
  · intro p q pq
    rcases pq with pq | pq
    · exact e.valid pq
    · obtain ⟨hq,hp,d⟩ := e.valid pq
      exact ⟨hp,hq,d.flip⟩
  · intro p hp ends
    rcases ends with eq | eq
    · subst p
      obtain ⟨x,hx⟩ := e.next hp distinct
      refine ⟨x, fun q => ⟨?_, fun eq => Or.inl ((hx q).mpr eq)⟩⟩
      exact fun pq => pq.elim (hx q).mp (fun h => False.elim (e.first h))
    · subst p
      obtain ⟨x,hx⟩ := e.prev hp (Ne.symm distinct)
      refine ⟨x, fun q => ⟨?_, fun eq => Or.inr ((hx q).mpr eq)⟩⟩
      exact fun pq => pq.elim (fun h => False.elim (e.last h)) (hx q).mp
  · intro p hp ns nt
    obtain ⟨x,hx⟩ := e.next hp nt
    obtain ⟨y,hy⟩ := e.prev hp ns
    refine ⟨x,y, ?_, fun q => or_congr (hx q) (hy q)⟩
    intro eq
    exact e.anti ((hx x).mpr rfl) ((hy x).mpr eq)
  · intro P step ps p hp
    exact (e.constant P (fun i j a =>
      ⟨step i j (Or.inl a), step j i (Or.inr a)⟩) p hp).mpr ps

end Peel
end ThinWrap
