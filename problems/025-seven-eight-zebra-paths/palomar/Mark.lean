module

public import Lower
public import Mixed
public import Pairing

@[expose] public section

namespace Splice
open Zebra Finset

def col {h w : ℕ} (x : Cell h w) := (x.1.val + x.2.val)%2

theorem flip {h w : ℕ} (a b : Cell h w) (m : Move a b) : col a + col b = 1 := by
  let d := fun (u v : ℕ) => max u v - min u v
  change (d a.1.val b.1.val = 2 ∧ d a.2.val b.2.val = 3) ∨
    (d a.1.val b.1.val = 3 ∧ d a.2.val b.2.val = 2) at m
  unfold d at m
  unfold col
  omega

def middle (n : ℕ) : Finset (Cell 7 n) := ({2,3,4} : Finset (Fin 7)) ×ˢ univ

theorem upper7 {n m : ℕ} (hn : 1 ≤ n) (h : HasZebraPath 7 n m) : m ≤ 6*n := by
  have hit (x y : Cell 7 n) (e : Move x y) : x ∈ middle n ∨ y ∈ middle n := by
    let d := fun (u v : ℕ) => max u v - min u v
    change (d x.1.val y.1.val = 2 ∧ d x.2.val y.2.val = 3) ∨
      (d x.1.val y.1.val = 3 ∧ d x.2.val y.2.val = 2) at e
    unfold d at e
    simp [middle,Fin.ext_iff]
    omega
  have both : ∃ x ∈ middle n, ∃ y ∈ middle n, col x ≠ col y := by
    refine ⟨(2,⟨0,by omega⟩),?_,(3,⟨0,by omega⟩),?_,?_⟩ <;> simp [middle,col]
  obtain ⟨_,p⟩ := h
  have hh := mixed_cover p (middle n) hit col flip both
  have len : (middle n).card = 3*n := by
    rw [middle,card_product,card_univ,Fintype.card_fin]
    congr
  omega

theorem seven_exact (n m : ℕ) (hn : 8 ≤ n ∨ n=6) :
    Physical.existsPath 7 n m ↔ m ≤ 6*n := by
  have e : seven n = 6*n := by
    rcases hn with u|rfl
    · simp [seven,u]
    · decide
  exact ⟨fun h => upper7 (by omega) ((Physical.sameDomain _ _ _).mp h),
         fun h => (all7 n m (by omega)).1⟩

/-- A point in just one of two balanced covers precludes equality. -/
theorem incompatible {V : Type*} [DecidableEq V] {adj : V → V → Prop}
    {m : ℕ} {f : Fin m → V} (p : IsPath adj f)
    (T U : Finset V) (ht : ∀ x y, adj x y → x ∈ T ∨ y ∈ T)
    (hu : ∀ x y, adj x y → x ∈ U ∨ y ∈ U)
    (color : V → ℕ) (change : ∀ x y, adj x y → color x + color y = 1)
    (s t : V → V) (hs : Function.Injective s) (ht' : Function.Injective t)
    (bt : ∀ x ∈ T, s x ∈ T ∧ color (s x) ≠ color x)
    (bu : ∀ x ∈ U, t x ∈ U ∧ color (t x) ≠ color x)
    (eq : U.card = T.card) (w : V) (inT : w ∈ T) (out : w ∉ U) : m < 2*T.card := by
  have b := mixed_cover p T ht color change ⟨s w,(bt w inT).1,w,inT,(bt w inT).2⟩
  by_contra! h
  have e : m = 2*T.card := by omega
  have coincide (i : Fin m) : f i ∈ T ↔ f i ∈ U := by
    rw [SixCenter.pattern p T ht e color change s hs bt i,
        SixCenter.pattern p U hu (by omega) color change t ht' bu i,eq]
  have one (i : Fin T.card) : ∃ j : Fin m, j.val/2=i.val ∧ f j ∈ T := by
    let a : Fin m := ⟨2*i.val,by omega⟩
    let c : Fin m := ⟨2*i.val+1,by omega⟩
    rcases ht _ _ (p.2 a c rfl) with v|v
    · exact ⟨a,by simp [a],v⟩
    · exact ⟨c,by simp only [c]; omega,v⟩
  choose pick idx mem using one
  let g (i : Fin T.card) : T := ⟨f (pick i),mem i⟩
  have inj : Function.Injective g := by
    intro i j eq'
    have same := p.1 (congrArg Subtype.val eq')
    exact Fin.ext ((idx i).symm.trans ((congrArg (fun k : Fin m => k.val/2) same).trans (idx j)))
  have onto : Function.Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,by simp⟩ |>.2
  obtain ⟨i,hi⟩ := onto ⟨w,inT⟩
  have v : f (pick i) = w := congrArg Subtype.val hi
  exact out (v ▸ (coincide (pick i)).mp (mem i))

def sq (x : Cell 8 8) : Prop :=
  x.1.val=3 ∨ x.1.val=4 ∨ ((x.1.val=2 ∨ x.1.val=5) ∧ 2 ≤ x.2.val%6) ∨
  ((x.1.val=0 ∨ x.1.val=7) ∧ (x.2.val%6=3 ∨ x.2.val%6=4))

instance (x : Cell 8 8) : Decidable (sq x) := by unfold sq; infer_instance

def T8 := univ.filter sq
def U8 := univ.filter (fun x => sq (Prod.swap x))
def ref8 (x : Cell 8 8) : Cell 8 8 := (⟨7-x.1.val,by omega⟩, x.2)
def rev8 (x : Cell 8 8) : Cell 8 8 := (x.1, ⟨7-x.2.val,by omega⟩)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
theorem board8 (m : ℕ) : Physical.existsPath 8 8 m ↔ m ≤ 55 := by
  refine ⟨fun h => ?_,fun h => (all8 8 m h).1⟩
  obtain ⟨f,p⟩ := (Physical.sameDomain _ _ _).mp h
  have ht : ∀ x y : Cell 8 8, Move x y → x ∈ T8 ∨ y ∈ T8 := by decide +kernel
  have hu : ∀ x y : Cell 8 8, Move x y → x ∈ U8 ∨ y ∈ U8 := by decide +kernel
  have it : Function.Injective ref8 := Function.LeftInverse.injective
    (show Function.LeftInverse ref8 ref8 from by unfold Function.LeftInverse; decide +kernel)
  have iu : Function.Injective rev8 := Function.LeftInverse.injective
    (show Function.LeftInverse rev8 rev8 from by unfold Function.LeftInverse; decide +kernel)
  have final := incompatible p T8 U8 ht hu col flip ref8 rev8 it iu
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (3,1) (by decide +kernel) (by decide +kernel)
  have size : T8.card=28 := by decide +kernel
  omega

#print axioms seven_exact
#print axioms incompatible
#print axioms board8
end Splice
