module

public import Lemma040.C16Fours

@[expose] public section

namespace Capacity16.Tetra
open Finset Weighted
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Row := Finset Nat
abbrev Family := Finset Row

def cells (x : Nat) : Row := (range 16).filter (fun i => x.testBit i)
def family (xs : List Nat) : Family := (xs.map cells).toFinset
def seven : Family := family [15,113,897,1170,2338,4372,1572]
def verts : Family := family [15,113,2338,4372]
def diags : Family := family [897,1170,1572]

def ribs : Row := {0,1,2,4,5,8}
def mids : Row := {10,9,7}
def tips : Row := {3,6,11,12}
def tags : Row := {13,14,15}

def inside (i : Nat) (S : Row) : Nat := if i ∈ S then 1 else 0
def cnt (S F : Row) : Nat := (S ∩ F).card
def price (i : Nat) : Nat := if i ∈ tags then 2 else if i ∈ tips then 5 else 8
def cost (S : Row) : Nat := ∑ i ∈ S, price i
def Hits (S : Row) : Prop := ∀ F ∈ seven, (S ∩ F).Nonempty

theorem split7 : seven = verts ∪ diags := by decide +kernel
theorem separate : Disjoint verts diags := by
  rw [disjoint_left]
  intro d hd
  exact (show ∀ F ∈ verts, F ∉ diags by decide +kernel) d hd

theorem verts_card : verts.card = 4 := by decide +kernel
theorem diags_card : diags.card = 3 := by decide +kernel

theorem of_four {A : Family} (eq : fours A = seven) {S : Row} (s : S ∈ seven) :
    S ∈ A ∧ S.card = 4 := by
  rw [← eq] at s
  exact mem_filter.mp s

theorem of_diag {A : Family} (eq : fours A = seven) {D : Row} (d : D ∈ diags) :
    D ∈ A := (of_four eq (by rw [split7]; exact mem_union_right _ d)).1

theorem hit_all {k v : Nat} {A : Family} {w : Row → Nat} (h : Weighted k v A w)
    (eq : fours A = seven) {S : Row} (s : S ∈ A) : Hits S :=
  fun F f => h.meet S s F (of_four eq f).1

theorem diag_filter {A : Family} (eq : fours A = seven) :
    A.filter (fun S => S ∈ diags) = diags := by
  ext S
  exact ⟨fun z => (mem_filter.mp z).2, fun z => mem_filter.mpr ⟨of_diag eq z,z⟩⟩

theorem count_sum (S F : Row) : (∑ i ∈ S, inside i F) = cnt S F := by
  simp only [inside,cnt,← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter]

theorem bit_sum (S : Row) (m : Nat) :
    (∑ i ∈ S, if m = i then 1 else 0 : Nat) = inside m S := by
  rw [sum_ite_eq,inside]

end Capacity16.Tetra
