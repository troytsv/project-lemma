module

public import Lemma034.FourChoice

@[expose] public section

namespace Chomp.Circuit
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden
variable {S U V A B C D W : Pool} {m N x y i j k p q r n : Nat}
variable {L H I J R : List Nat} {f g w : Nat → Nat}
def tags : List Nat := [0,1,2,3,4,5,6,7,8]
def west : List Nat := [1,2,3]
def east : List Nat := [4,5,6,7,8]
def ink : List Nat := [3,6,7,8]
def ports : List (List Nat) := [
  [9],[10],
  [9,10,0,1,2,3],[9,10,0,4,5,6,7,8],
  [9,10,0,1],[9,10,0,3],
  [9,10,0,4],[9,10,0,6],
  [9,10,0,6,7,8],[9,10,0,4,5,8],[9,10,0,4,5,7],
  [9,10,2,3],[9,10,1,2],
  [9,1,2,3],[10,1,2,3],[0,1,2,3],
  [9,4,5,6,7,8],[10,4,5,6,7,8],[0,4,5,6,7,8],
  [0],[1],[2],[3],[4],[5],[6],[7],[8]]

def see (f : Nat → Nat) (L : List Nat) : Pool := fun x => ∃ i ∈ L, f i=x

def left (L R : List Nat) : List Nat := L.filter (fun x => decide (x∉R))
def keep (L R : List Nat) : List Nat := L.filter (fun x => decide (x∈R))
def hue (L : List Nat) : Nat := (keep L ink).length%2

abbrev meets (L R : List Nat) := ∃ i ∈ L, i∈R
abbrev over (L R : List Nat) := ∀ i ∈ L, i∈R

def Valid (L : List Nat) := L.Nodup ∧ over L tags

def Marks (f : Nat → Nat) (N : Nat) (L : List Nat) :=
  (∀ i ∈ L, f i<N) ∧ ∀ i ∈ L, ∀ j ∈ L, f i=f j → i=j

def trace (S C D : Pool) (f : Nat → Nat) (p : Nat) (R : List Nat) :=
  Atom S p ∧ (∀ i ∈ tags, above S p (f i) ↔ i∈R) ∧
  (∀ i, C i → (above S p i ↔ 9∈R)) ∧ (∀ i, D i → (above S p i ↔ 10∈R))

structure Frame (S C D : Pool) (N : Nat) (f : Nat → Nat) : Prop where
  grid : Marks f N tags
  wc : apart (see f tags) C
  wd : apart (see f tags) D
  cd : apart C D
  has : ∀ R ∈ ports, ∃ p, trace S C D f p R
  exactHit : ∀ p, support S (see f tags) p → ∃ R ∈ ports, trace S C D f p R
  sides : ∀ p, Atom S p → ¬underTop S (see f tags) p → underTop S C p → ¬underTop S D p

structure Balance (S : Pool) (N : Nat) (f g w : Nat → Nat) : Prop where
  pos : Marks g N ink
  under : ∀ i ∈ ink, Atom S (g i) ∧ ∀ j ∈ tags, above S (g i) (f j) ↔ i=j
  mates : ∀ p, p<N → support S (see f tags) p → ¬see g ink p →
    w p<N ∧ w p≠p ∧ w (w p)=p ∧ ¬see g ink (w p) ∧ Atom S (w p) ∧
    ∀ i ∈ tags, above S p (f i) ↔ above S (w p) (f i)

theorem tag_ok : Valid tags :=
  ⟨by decide,fun _ h => h⟩

theorem ink_ok : ∀ i ∈ ink, i∈tags := by decide

theorem left_mem : i∈left L R ↔ i∈L ∧ i∉R := by simp [left]
theorem keep_mem : i∈keep L R ↔ i∈L ∧ i∈R := by simp [keep]

theorem Valid.left_ok (h : Valid L) (R : List Nat) : Valid (left L R) :=
  ⟨h.1.filter _,fun _ a => h.2 _ (left_mem.mp a).1⟩

theorem Valid.keep_ok (h : Valid L) (R : List Nat) : Valid (keep L R) :=
  ⟨h.1.filter _,fun _ a => h.2 _ (keep_mem.mp a).1⟩
end Chomp.Circuit
