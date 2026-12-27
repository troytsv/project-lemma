module

public import Lemma034.CardKind

@[expose] public section

namespace Chomp.Circuit
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden
variable {S U V A B C D W : Pool} {m N x y i j k p q r n : Nat}
variable {L H I J R : List Nat} {f g w : Nat → Nat}
abbrev both (R : List Nat) := 9∈R ∧ 10∈R
abbrev side (L : List Nat) := ∃ R ∈ ports, over L R
abbrev bare (L : List Nat) := 0∉L
abbrev pair (L : List Nat) (r : Nat) :=
  bare L ∧
  ((Lite (keep L west) ∧ Lite (keep L east)) ∨
    (Deep (keep L west) ∧ Deep (keep L east))) ∧
  (hue (keep L west)+hue (keep L east))%2=r

abbrev cross (L : List Nat) :=
  bare L ∧ (keep L west).length%2≠(keep L east).length%2

theorem divide (l : Valid L) (b : bare L) :
    ∀ x, see f L x ↔ see f (keep L west) x ∨ see f (keep L east) x := by
  have all : ∀ i ∈ tags, i≠0 → i∈west ∨ i∈east := by decide
  intro x
  constructor
  · rintro ⟨i,a,rfl⟩
    exact (all i (l.2 i a) (fun e => b (e ▸ a))).imp
      (fun t => ⟨i,keep_mem.mpr ⟨a,t⟩,rfl⟩) (fun t => ⟨i,keep_mem.mpr ⟨a,t⟩,rfl⟩)
  exact fun a => a.elim (see_mono (fun _ t => (keep_mem.mp t).1) _)
    (see_mono (fun _ t => (keep_mem.mp t).1) _)

theorem Frame.separate (h : Frame S C D N f) (l : Valid L) :
    apart (see f (keep L west)) (see f (keep L east)) := by
  have sep : ∀ i ∈ west, i∉east := by decide
  rintro _ ⟨i,a,rfl⟩ ⟨j,b,e⟩
  obtain ⟨x,y⟩ := keep_mem.mp a
  obtain ⟨u,v⟩ := keep_mem.mp b
  exact sep i y ((h.grid.2 j (l.2 j u) i (l.2 i x) e) ▸ v)

theorem Frame.independent (h : Frame S C D N f) (l : Valid L) :
    apart (support S (see f (keep L west))) (support S (see f (keep L east))) := by
  have split : ∀ R ∈ ports, meets west R → ¬meets east R := by decide
  intro x a b
  obtain ⟨R,c,v⟩ := h.exactHit x (liftHit (l.keep_ok _) a)
  obtain ⟨i,t,p⟩ := (v.hit (l.keep_ok _)).mp a
  obtain ⟨j,u,q⟩ := (v.hit (l.keep_ok _)).mp b
  exact split R c ⟨i,(keep_mem.mp t).2,p⟩ ⟨j,(keep_mem.mp u).2,q⟩

theorem Frame.under (h : Frame S C D N f) (l : Valid L) (s : side L) :
    Shared S (see f L) := by
  obtain ⟨R,t,e⟩ := s
  obtain ⟨p,u⟩ := h.has R t
  exact ⟨p,u.1,u.common l e⟩

theorem supporting (s : side R) : side (keep L R) := by
  obtain ⟨H,t,u⟩ := s
  exact ⟨H,t,fun _ a => u _ (keep_mem.mp a).2⟩

theorem Frame.subwest (h : Frame S C D N f) (l : Valid L) :
    Shared S (see f (keep L west)) :=
  h.under (l.keep_ok _) (supporting (by decide : side west))

theorem Frame.subeast (h : Frame S C D N f) (l : Valid L) :
    Shared S (see f (keep L east)) :=
  h.under (l.keep_ok _) (supporting (by decide : side east))
end Chomp.Circuit
