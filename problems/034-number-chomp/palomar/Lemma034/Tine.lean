module

public import Lemma034.WarpPlant
public import Lemma034.Frill

@[expose] public section

namespace Chomp.Loom.Tine

variable {Z : Chain.Net} {D : Grid Z} {S : Script D}
variable {h k : Block} {x y z : Nat}

/- Read only the fresh keys. Ordinary sums have weight zero, while every
   difference seed − row, even the omitted one, reads back the seed. -/
private def weight (S : Script D) : Lamp
  | .fresh h => S.seed h
  | _ => 0

private noncomputable def tag (S : Script D) (y : Nat) : Nat :=
  (S.read (weight S) y).toNat

private theorem row (p : S.E x) : Spells S x 3 (weight S) 0 := by
  obtain ⟨c,v,rfl⟩ := p
  have e : score (weight S) c = 0 := by cases c <;> rfl
  exact e ▸ S.cellSpell v (weight S)

private theorem ordinary (p : S.E x) (q : S.E z) :
    tag S (x+z) = 0 ∧ Spells S (x+z) 6 (weight S) 0 := by
  have a : Spells S (x+z) 6 (weight S) 0 := (row p).append (row q)
  exact ⟨by unfold tag; rw [Script.correct a (by decide)]; rfl, a⟩

private theorem fresh (o : D.okay h) (p : S.E x) (e : S.seed h = x+y) :
    tag S y = S.seed h ∧ Spells S y 6 (weight S) (S.seed h) := by
  have a := (S.seedSpell o (weight S)).remove (row p) (by omega)
  rw [show S.seed h-x=y by omega] at a
  change Spells S y (1+3) (weight S) ((S.seed h : Int)-0) at a
  rw [Int.sub_zero] at a
  exact ⟨by unfold tag; rw [Script.correct a (by decide), Int.toNat_natCast],
         a.promote (by decide)⟩

private theorem positive (S : Script D) (o : D.okay h) : 0 < S.seed h := by
  have := S.seedBound o
  have := Script.size (D:=D)
  omega

private theorem unique (o : D.okay h) (v : D.okay k) (e : S.seed h = S.seed k) :
    h=k := by
  let F : Lamp := fun | .fresh j => if h=j then 1 else 0 | _ => 0
  have t := (S.seedSpell o F).near (S.seedSpell v F) (by decide) (by omega) (by omega)
  by_cases w : h=k
  · exact w
  simp [F,w] at t

theorem missing (S : Script D) (o : D.okay h) : ¬ S.W (S.missing h) := by
  have a := (fresh o (S.pointCell o false) (S.missingVal o)).1
  rintro (⟨_,x,z,p,q,e⟩ | ⟨k,v,x,p,n,e⟩)
  · rw [e,(ordinary p q).1] at a
    exact (Nat.ne_of_gt (positive S o)) a.symm
  have u := unique (S:=S) o v (a.symm.trans (fresh v p e).1)
  subst k
  exact n (Nat.add_right_cancel (e.symm.trans (S.missingVal o)))

theorem layout (S : Script D) : Band.Layout S.E S.W S.T (scale D) S.edge := by
  refine ⟨S.edgeCell, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c,v,rfl⟩
    exact S.lastBound v
  · intro i p
    have := Script.rowBound p
    unfold scale
    omega
  · intro i p
    have := Script.wide (Script.spareW p)
    unfold scale
    omega
  · intro i j p q
    constructor
    · rintro t (⟨n,_⟩ | ⟨h,o,x,v,_,e⟩)
      · exact n t
      exact (Nat.ne_of_gt (positive S o)) ((fresh o v e).1.symm.trans (ordinary p q).1)
    intro n
    exact Classical.byContradiction fun a => n (.inl ⟨a,i,j,p,q,rfl⟩)
  · intro i t
    obtain ⟨p,v,q,w,e⟩ := Frill.reached S.view i t
    exact ⟨p,q,v,w,e⟩

private theorem marked (p : S.W y) : Spells S y 6 (weight S) (tag S y) := by
  rcases p with ⟨_,x,z,u,v,rfl⟩ | ⟨h,o,x,v,_,e⟩
  · rw [(ordinary u v).1]
    exact (ordinary u v).2
  rw [(fresh o v e).1]
  exact (fresh o v e).2

private theorem source (p : S.W y) (n : tag S y ≠ 0) :
    ∃ h, S.extra y h ∧ tag S y = S.seed h := by
  rcases p with ⟨_,x,z,u,v,rfl⟩ | ⟨h,a⟩
  · exact False.elim (n (ordinary u v).1)
  refine ⟨h,a,?_⟩
  obtain ⟨o,x,v,_,e⟩ := a
  exact (fresh o v e).1

theorem markers (S : Script D) : ∃ f, Screen.Markers S.E S.W S.G f := by
  refine ⟨tag S, ?_, ?_, ?_, ?_⟩
  · intro x y a b p q u v e
    have h := ((row p).append (marked q)).near ((row u).append (marked v))
      (by decide) (by omega) (by omega)
    omega
  · rintro y (⟨_,a⟩ | ⟨h,o,x,v,_,e⟩) z
    · exact a
    exact False.elim ((Nat.ne_of_gt (positive S o)) ((fresh o v e).1.symm.trans z))
  · intro y p n
    obtain ⟨h,⟨_,x,v,_,e⟩,w⟩ := source p n
    exact ⟨x,v,w.trans e⟩
  · intro y p n
    obtain ⟨h,a,w⟩ := source p n
    rw [w]
    refine ⟨_,S.rowActive a.1,?_⟩
    rintro ⟨q,v,e⟩
    have eq := Nat.add_left_cancel (e.symm.trans (S.missingVal a.1))
    exact missing S a.1 (eq ▸ v)

end Chomp.Loom.Tine
