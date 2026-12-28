module

public import Lemma040.Relabel
public import Lemma040.LocalEnd

@[expose] public section

namespace Heavy.Global
open Column Finset
set_option autoImplicit false

/-- A class of physical supports stable under pullback by a permutation
preserving F as a set. No order or invariance is required of the forbidden list. -/
structure Stable (F : List Nat) (C : Family → Prop) : Prop where
  good : ∀ P, C P → Eligible F P
  pull : ∀ (e : Equiv.Perm Nat), fixes e → send e (fam F) = fam F →
    ∀ P, C P → C (send e.symm P)

/-- Validity quantifies over every member satisfying the positive conditions,
including members not previously encountered. -/
def Prior (F : List Nat) (C : Family → Prop) (s : Frame) : Prop :=
  ∀ P, C P → Has F s P → Avoids s P

def Settled (F : List Nat) (C : Family → Prop) (s : Frame) : Prop :=
  Fits F s → Prior F C s → ∀ P, C P → Has F s P → False

def Transported (s : Frame) (p sources : List Nat) : Frame :=
  {s with known := sources.map (move p) ++ s.known}

variable {F : List Nat} {C : Family → Prop} {s : Frame}

theorem positive_iff {P : Family} :
    Has F s P ↔ fam (s.need F) ⊆ P := by
  constructor
  · intro h S hS
    obtain ⟨x,hx,rfl⟩ := in_fam.mp hS
    exact h x hx
  · intro h a ha
    exact h (in_fam.mpr ⟨a,ha,rfl⟩)

theorem fixed_need (e : Equiv.Perm Nat)
    (hf : send e (fam F) = fam F)
    (hg : send e (fam s.fours) = fam s.fours)
    (hm : send e (fam s.larger) = fam s.larger) :
    send e (fam (s.need F)) = fam (s.need F) := by
  have un (A B : Family) : send e (A ∪ B) = send e A ∪ send e B := by
    unfold send
    exact image_union _ _
  rw [Frame.need,fam_append,fam_append,un,un,hf,hg,hm]

theorem use_image {p src : List Nat} (closed : Stable F C) (prior : Prior F C s)
    (vp : validPerm p = true) (tr : Transport F s p src) :
    Prior F C (Transported s p src) := by
  obtain ⟨e,ef,acts,sets⟩ := turn vp
  have hf := sets _ _ tr.fixedF
  have fixed := fixed_need (F := F) (s := s) e hf (sets _ _ tr.fixedG) (sets _ _ tr.fixedM)
  intro P hP pos
  change Has F s P at pos
  have fixedBack : send e.symm (fam (s.need F)) = fam (s.need F) := by
    have u := undo e (fam (s.need F))
    rwa [fixed] at u
  have posBack : Has F s (send e.symm P) := by
    rw [positive_iff]
    have hh := send_mono e.symm (positive_iff.mp pos)
    rwa [fixedBack] at hh
  have excBack := prior _ (closed.pull e ef hf P hP) posBack
  have exc := prior _ hP pos
  intro a ha mem
  change a ∈ (src.map (move p) ++ s.known) ++ s.banned at ha
  rw [List.append_assoc] at ha
  rcases List.mem_append.mp ha with im | old
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp im
    have unseen := excBack x (List.mem_append.mpr (Or.inl (tr.earlier x hx)))
    apply unseen
    rw [← acts] at mem
    exact mem_image.mpr ⟨_,mem,back e _⟩
  · exact exc a old mem

theorem child_prior {x : Nat} (prior : Prior F C s) : Prior F C (s.child x) := by
  intro P hP pos a ha
  rw [child_deny] at ha
  exact prior P hP (has_child.mp pos).1 a ha

theorem next_prior {J : List Nat} (prior : Prior F C s)
    (gone : ∀ P, C P → Has F s P → ∀ x ∈ J, cells x ∉ P) :
    Prior F C (s.next J) := by
  intro P hP pos a ha
  change a ∈ J ++ s.deny at ha
  rcases List.mem_append.mp ha with new | old
  · exact gone _ hP pos a new
  · exact prior _ hP pos a old

theorem use_entry {x : Nat} (root : Root F) (ok : canOpen F s x = true)
    (branch : Settled F C (s.child x)) (later : Settled F C (s.next [x])) :
    Settled F C s := by
  intro fit prior P hP pos
  have child := branch (child_fits root fit (unpackAnd ok).1) (child_prior prior)
  have parent : Prior F C (s.next [x]) := by
    apply next_prior prior
    intro Q hQ need a ha live
    obtain rfl := List.mem_singleton.mp ha
    exact child Q hQ (has_child.mpr ⟨need,live⟩)
  exact later ⟨fit.distinct,fit.apart,fit.size,fit.small⟩ parent P hP pos

end Heavy.Global
