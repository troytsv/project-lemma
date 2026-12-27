module

public import Proof.Front
public import Proof.Extension
public import Proof.Balance

@[expose] public section

namespace Thin
open Zebra Finset

/-- A listed single-family cycle. Middle cells of that family occur
    without exception. No count or alignment of the other cycle is assumed. -/
def ColourLoop (r n a : ℕ) {m : ℕ} (f : Fin m → Cell (3*r+1) n) :=
  IsPath (Leap r) f ∧ Closes (Leap r) f ∧
  (∀ i, family r (coords (f i))=a) ∧
  (∀ x, Middle x → tone x=a → ∃ i, f i=x) ∧
  ∃ u v, Boundary r a u v ∧ Link true f u v

variable {r n a b m l : ℕ} {P Q : Trace Point}
variable {f : Fin m → Cell (3*r+1) n} {g : Fin l → Cell (3*r+1) n}

theorem name_middle {z : Cell (3*r+1) n} (mx : Middle z) :
    family r (coords z) = tone z := by
  rw [family,ite_eq_left (show r≤(coords z).1 ∧ (coords z).1≤2*r from mx)]
  rfl

theorem ColourLoop.front (H : ColourLoop r n a f) : ∃ A, Front r n a A ∧ A.n=m := by
  obtain ⟨p,c,s,h,x,y,t,u⟩ := H
  have := c.1
  obtain ⟨A,L⟩ := record (by omega) p.1
  refine ⟨A,⟨⟨fun _ j => L.inside j,?_⟩,?_,?_,⟨x,y,t,Trace.bond_true.mp (L.link.mpr u)⟩⟩,L.1⟩
  · intro z w step
    exact Link.jump p (fun _ => c) (L.link.mp (Trace.bond_true.mpr step))
  · intro z j
    obtain ⟨i,rfl⟩ := L.has.mp j
    exact s i
  intro z inside isMark onSide
  let v : Cell (3*r+1) n := (⟨z.1,inside.1⟩,⟨z.2,inside.2⟩)
  obtain ⟨i,t'⟩ := h v isMark ((name_middle (z:=v) isMark).symm.trans onSide)
  exact L.has.mpr ⟨i,congrArg coords t'⟩

def marks (f : Fin m → Cell (3*r+1) n) := (touched (band r n) f).image f

theorem ColourLoop.marks (H : ColourLoop r n a f) (x : Cell (3*r+1) n) :
    x ∈ Thin.marks f ↔ x ∈ band r n ∧ tone x=a := by
  constructor
  · intro hx
    have m' := cover_visit (band r n) f hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨m',(name_middle ((mem_band _).mp m')).symm.trans (H.2.2.1 i)⟩
  rintro ⟨h,t⟩
  obtain ⟨i,rfl⟩ := H.2.2.2.1 x ((mem_band _).mp h) t
  exact mem_image.mpr ⟨i,seen.mpr h,rfl⟩

theorem ColourLoop.count (H : ColourLoop r n a f) : 2*(Thin.marks f).card=m := by
  obtain ⟨p,c,s,_⟩ := H
  have step (i : Fin m) : Leap r (f i) (f (turn i)) := by
    by_cases g : i.val+1<m
    · exact p.2 _ _ (turn_val i g)
    have z : i.val+1=m := by omega
    exact c.2 i _ z (turn_last _ z)
  have all : touched (band r n) f ∪ ahead (band r n) f=univ := by
    apply eq_univ_of_forall
    intro i
    exact mem_union.mpr ((band_hit _ _ (step i)).imp seen.mpr seen_next.mpr)
  have none : touched (band r n) f ∩ ahead (band r n) f=∅ := by
    apply eq_empty_of_forall_notMem
    intro i h
    obtain ⟨u,v⟩ := in_pairs.mp h
    exact family_ne (x:=coords (f i)) (y:=coords (f (turn i))) (r:=r)
      ((mem_band _).mp u) ((mem_band _).mp v) (step i) ((s i).trans (s _).symm)
  have z := card_union_add_card_inter (touched (band r n) f) (ahead (band r n) f)
  rw [all,none,card_empty,Nat.add_zero,card_univ,Fintype.card_fin,advance_size] at z
  rw [Thin.marks,card_image_of_injective _ p.1,Nat.two_mul]
  exact z.symm

/-- The two lengths need not coincide. Their sum is forced even at odd widths. -/
theorem ColourLoop.sum (H : ColourLoop r n a f) (G : ColourLoop r n b g)
    (ha : a<2) (hb : b<2) (ne : a≠b) : m+l=2*(r+1)*n := by
  have all : Thin.marks f ∪ Thin.marks g=band r n := by
    ext x
    rw [mem_union,H.marks,G.marks]
    have h : tone x=a ∨ tone x=b := by unfold tone; omega
    tauto
  have none : Thin.marks f ∩ Thin.marks g=∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    rw [mem_inter,H.marks,G.marks] at h
    exact ne (h.1.2.symm.trans h.2.2)
  have z := card_union_add_card_inter (Thin.marks f) (Thin.marks g)
  rw [all,none,card_empty,Nat.add_zero,band_card] at z
  have h := H.count
  have e := G.count
  rw [Nat.mul_assoc]
  omega

end Thin
