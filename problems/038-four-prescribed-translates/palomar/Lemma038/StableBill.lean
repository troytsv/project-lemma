module

public import Lemma038.StableDirect
public import Lemma038.StablePay

@[expose] public section

/-! A full row supporting two incoming arrows can pass on at most one
cycle. Thus counting the rows behind a singleton uses two different
rates, one for a direct cycle and two for each full fork. -/
namespace AbelianFour.Stability
open AbelianTriple Finset
open scoped Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] {S T : Finset G} {y s z : G}

def C (S T : Finset G) (y p : G) : Prop :=
  ∃ x ∈ S, Direct S T y p x

def V (S T : Finset G) (y s p : G) : Prop :=
  ∃ x ∈ S, Full S T x ∧ Fork S T x ∧ Pay S T y s p x

def directRows (S T : Finset G) (y : G) : Finset G :=
  S.filter fun x => ∃ p ∈ T, Direct S T y p x

def forkRows (S T : Finset G) (y s : G) : Finset G :=
  S.filter fun x => Full S T x ∧ Fork S T x ∧ ∃ p ∈ T, Pay S T y s p x

def tripleRows (S T : Finset G) (z : G) : Finset G :=
  S.filter fun x => Full S T x ∧ TriplePay S T z x

variable [DecidableEq G]

def Cslot (S T : Finset G) (y s : G) : Finset G := (T.erase s).filter (C S T y)
def Vslot (S T : Finset G) (y s : G) : Finset G := (T.erase s).filter (V S T y s)

def block (S T : Finset G) (y : G) : Finset G :=
  insert y (directRows S T y)

def bill (S T : Finset G) (y s : G) : Finset G :=
  block S T y ∪ (forkRows S T y s).biUnion (block S T)

def ones (S T : Finset G) (z : G) : Finset G :=
  (columns S T z).biUnion fun s => bill S T (z-s) s

def threes (S T : Finset G) (z : G) : Finset G :=
  (tripleRows S T z).biUnion (block S T)

omit [AddCommGroup G] in
private lemma countBy (A B : Finset G) (f : G → G → Prop)
    (total : ∀ x ∈ A, ∃ p ∈ B, f p x)
    (uniq : ∀ p x w, f p x → f p w → x=w) :
    A.card ≤ B.card := by
  let L := fun p => A.filter (f p)
  have sub : A ⊆ B.biUnion L := by
    intro x hx
    obtain ⟨p,hp,e⟩ := total x hx
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx,e⟩⟩
  have bound : ∀ p ∈ B, (L p).card ≤ 1 := by
    intro p _
    apply card_le_one.mpr
    intro x hx w hw
    exact uniq p x w (mem_filter.mp hx).2 (mem_filter.mp hw).2
  simpa using (card_le_card sub).trans (cover_card B L 1 bound)

lemma direct_count (sing : Single S T y s) :
    (directRows S T y).card ≤ (Cslot S T y s).card := by
  refine countBy _ _ (Direct S T y) ?_ (fun _ _ _ a b => Direct.same a b)
  intro x hx
  obtain ⟨hx,p,hp,d⟩ := mem_filter.mp hx
  have ne : p ≠ s := by
    rintro rfl
    obtain ⟨q,_,_,h,_,e,_⟩ := d
    exact sing q h.ha e.1 e.2.1
  exact ⟨p,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hp⟩,x,hx,d⟩,d⟩

lemma fork_count (S T : Finset G) (y s : G) :
    (forkRows S T y s).card ≤ (Vslot S T y s).card := by
  refine countBy _ _ (Pay S T y s) ?_ (fun _ _ _ a b => Pay.same a b)
  intro x hx
  obtain ⟨hx,full,fork,p,hp,d⟩ := mem_filter.mp hx
  exact ⟨p,mem_filter.mpr ⟨mem_erase.mpr ⟨d.mem.2.symm,hp⟩,x,hx,full,fork,d⟩,d⟩

lemma block_bound (full : Full S T y) : (block S T y).card ≤ 2 := by
  have one : (directRows S T y).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx w hw
    obtain ⟨_,_,a⟩ := (mem_filter.mp hx).2
    obtain ⟨_,_,b⟩ := (mem_filter.mp hw).2
    exact a.full_same b full
  exact (card_insert_le _ _).trans (by omega)

lemma bill_bound (sing : Single S T y s) : (bill S T y s).card ≤
    1 + (Cslot S T y s).card + 2 * (Vslot S T y s).card := by
  have a : (block S T y).card ≤ (directRows S T y).card + 1 := card_insert_le _ _
  have b := cover_card (forkRows S T y s) (block S T) 2
    (fun _ hx => block_bound (mem_filter.mp hx).2.1)
  have c := direct_count sing
  have v := fork_count S T y s
  unfold bill
  exact (card_union_le _ _).trans (by omega)

lemma threes_bound (S T : Finset G) (z : G) : (threes S T z).card ≤ 2 := by
  have one : (tripleRows S T z).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx w hw
    obtain ⟨xS,_,a⟩ := mem_filter.mp hx
    exact a.same (mem_filter.mp hw).2.2 xS
  exact (cover_card _ _ 2 (fun _ hx => block_bound (mem_filter.mp hx).2.1)).trans (by omega)

end
end AbelianFour.Stability
