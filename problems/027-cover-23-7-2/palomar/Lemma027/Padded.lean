module

public import Lemma027.Seven
public import Lemma027.Direct

@[expose] public section

namespace SmallSeven
open Machine

def onBlock {v : ℕ} (B : Finset (Fin v)) (i : ℕ) : Bool :=
  if h : i < v then decide (⟨i,h⟩ ∈ B) else false

def matrix {v b : ℕ} (B : Fin b → Finset (Fin v)) (i j : ℕ) : Bool :=
  if h : j < b then onBlock (B ⟨j,h⟩) i else false

theorem onBlock_true {v i} {B : Finset (Fin v)} (h : i < v) :
    onBlock B i = true ↔ (⟨i,h⟩ : Fin v) ∈ B := by simp [onBlock,h]

theorem onBlock_total {v} (B : Finset (Fin v)) :
    total (fun i => (onBlock B i).toNat) v = B.card := by
  induction B using Finset.induction_on with
  | empty =>
    have e : ∀ i < v, (onBlock (∅ : Finset (Fin v)) i).toNat = 0 :=
      fun i hi => by simp [onBlock,hi]
    rw [tExt (g:=fun _ => 0) e,tSelf];simp
  | @insert a s ha ih =>
    have e : total (fun i => (onBlock (insert a s) i).toNat) v =
        total (fun i => (onBlock s i).toNat + (if i = a.val then 1 else 0)) v := by
      apply tExt
      intro i hi
      by_cases h : i = a.val
      · subst i; simp [onBlock,ha]
      have hn : (⟨i,hi⟩ : Fin v) ≠ a := fun t => h (congrArg Fin.val t)
      simp [onBlock,hi,h,hn]
    rw [e,tAdd,ih,spike,Finset.card_insert_of_notMem ha]
    simp

theorem colTotal {v b j} (B : Fin b → Finset (Fin v)) (hj : j < b) :
    total (fun i => val (matrix B) i j) v = (B ⟨j,hj⟩).card := by
  simp only [val,matrix,hj,↓reduceDIte]; exact onBlock_total _

theorem toMatrix {v b} {B : Fin b → Finset (Fin v)} (h : Covers v b B) :
    Incidence (matrix B) v b := by
  constructor
  · intro j hj; rw [colTotal B hj]; exact h.1 _
  intro x hx y hy ne
  obtain ⟨j,a,c⟩ := h.2 ⟨x,hx⟩ ⟨y,hy⟩ (fun e => ne (congrArg Fin.val e))
  refine ⟨j.val,j.isLt,?_⟩
  simp only [matrix,j.isLt,↓reduceDIte,Fin.eta]
  exact ⟨(onBlock_true hx).mpr a,(onBlock_true hy).mpr c⟩

def whole (v : ℕ) : Finset (Fin v) := (List.finRange v).toFinset

theorem memWhole {v} (x : Fin v) : x ∈ whole v :=
  List.mem_toFinset.mpr (List.mem_finRange x)

theorem wholeCard (v : ℕ) : (whole v).card = v := by
  rw [whole,List.toFinset_card_of_nodup (List.nodup_finRange _),List.length_finRange]

theorem fill (h : Possible 23 15) : ∃ X, Good X := by
  obtain ⟨B,hB⟩ := h
  have large : 7 ≤ (whole 23).card := by rw [wholeCard]; decide
  have ext (j : Fin 15) : ∃ S, B j ⊆ S ∧ S.card = 7 := by
    obtain ⟨S,h1,_,h3⟩ := Finset.exists_subsuperset_card_eq
      (show B j ⊆ whole 23 from fun x _ => memWhole x) (hB.1 j) large
    exact ⟨S,h1,h3⟩
  let D j := Classical.choose (ext j)
  have hd (j) : B j ⊆ D j ∧ (D j).card = 7 := Classical.choose_spec (ext j)
  have dc : Covers 23 15 D := by
    refine ⟨fun i => Nat.le_of_eq (hd i).2,?_⟩
    intro x y xy
    obtain ⟨j,xj,yj⟩ := hB.2 x y xy
    exact ⟨j,(hd j).1 xj,(hd j).1 yj⟩
  exact ⟨_,compiled (toMatrix dc) (fun j hj => (colTotal D hj).trans (hd _).2)⟩

theorem moreBlocks {v b c} (h : Possible v b) (bc : b ≤ c) : Possible v c := by
  obtain ⟨B,cap,pair⟩ := h
  let D : Fin c → Finset (Fin v) := fun i => if k : i.val < b then B ⟨i.val,k⟩ else ∅
  refine ⟨D,?_,?_⟩
  · intro i; unfold D; split
    · exact cap _
    simp
  intro x y xy
  obtain ⟨i,a,d⟩ := pair x y xy
  exact ⟨⟨i.val,Nat.lt_of_lt_of_le i.isLt bc⟩, by simpa [D] using a,by simpa [D] using d⟩

theorem fewerPoints {v u b} (h : Possible v b) (uv : u ≤ v) : Possible u b := by
  obtain ⟨B,cap,pair⟩ := h
  let f : Fin u → Fin v := fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt uv⟩
  have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val v) e)
  let D : Fin b → Finset (Fin u) := fun j => (whole u).filter (fun i => f i ∈ B j)
  refine ⟨D,?_,?_⟩
  · intro i
    apply Nat.le_trans _ (cap i)
    exact Finset.card_le_card_of_injOn f (fun _ hx => (Finset.mem_filter.mp hx).2) inj.injOn
  intro x y hxy
  obtain ⟨i,a,d⟩ := pair (f x) (f y) (fun e => hxy (inj e))
  exact ⟨i,Finset.mem_filter.mpr ⟨memWhole _,a⟩,Finset.mem_filter.mpr ⟨memWhole _,d⟩⟩

theorem exclusion (checked : Dead 0 0) : ¬ Possible 23 15 := by
  intro h
  obtain ⟨X,g⟩ := fill h
  exact noRows checked g

end SmallSeven
