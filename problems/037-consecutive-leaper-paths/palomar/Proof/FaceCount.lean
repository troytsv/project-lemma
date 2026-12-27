/- Each trail stays in one family and starts and ends on middle squares.
   In cyclic indexing the artificial last-to-first pair is therefore the
   only pair of successive middle visits. -/
module

public import Proof.Face
public import Proof.Physical
public import Proof.Turning

@[expose] public section

namespace Thin.Cord
open Zebra Finset

variable {r n a : ℕ} {x y z w : Point} {P Q : Trace Point}

/-- Count a single trail. It need not cover its family. -/
theorem trail_count (h : Trail r n P) (left : Band r P.first) (right : Band r P.last)
    (side : ∀ ⦃p⦄, P.Has p → family r p=a) :
    ∃ U : Finset (Cell (3*r+1) n), (∀ p, p ∈ U ↔ p ∈ band r n ∧ P.Has (coords p)) ∧
      P.n+1=2*U.card := by
  obtain ⟨f,path,read⟩ := read_trail h rfl
  have pos := P.pos
  let last : Fin P.n := ⟨P.n-1,by omega⟩
  have finish : last.val+1=P.n := by dsimp only [last]; omega
  have endMark : f last ∈ band r n := by
    rw [mem_band]
    change Band r (coords (f last))
    rw [read]
    exact right
  have startMark : f (turn last) ∈ band r n := by
    rw [mem_band]
    change Band r (coords (f (turn last)))
    rw [read,turn_last last finish]
    exact left
  have same (i : Fin P.n) : family r (coords (f i))=a :=
    side ⟨i.val,i.isLt,(read i).symm⟩
  have step (i : Fin P.n) (hi : i≠last) : Leap r (f i) (f (turn i)) := by
    have ne : i.val≠last.val := fun e => hi (Fin.ext e)
    exact path.2 _ _ (turn_val i (by omega))
  have all : touched (band r n) f ∪ ahead (band r n) f=univ := by
    apply eq_univ_of_forall
    intro i
    by_cases hi : i=last
    · subst i
      exact mem_union.mpr (.inl (seen.mpr endMark))
    exact mem_union.mpr ((band_hit _ _ (step i hi)).imp seen.mpr seen_next.mpr)
  have one : touched (band r n) f ∩ ahead (band r n) f={last} := by
    ext i
    rw [mem_singleton]
    constructor
    · intro hi
      by_contra ne
      obtain ⟨u,v⟩ := in_pairs.mp hi
      exact family_ne (x:=coords (f i)) (y:=coords (f (turn i))) (r:=r)
        ((mem_band _).mp u) ((mem_band _).mp v) (step i ne)
        ((same i).trans (same _).symm)
    rintro rfl
    exact in_pairs.mpr ⟨endMark,startMark⟩
  have count := card_union_add_card_inter (touched (band r n) f) (ahead (band r n) f)
  rw [all,one,card_univ,Fintype.card_fin,card_singleton,advance_size] at count
  refine ⟨(touched (band r n) f).image f,?_,?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact ⟨seen.mp hi,⟨i.val,i.isLt,(read i).symm⟩⟩
    rintro ⟨hp,i,hi,e⟩
    have eq : f ⟨i,hi⟩=p := coords_inj ((read ⟨i,hi⟩).trans e)
    exact mem_image.mpr ⟨⟨i,hi⟩,seen.mpr (eq.symm ▸ hp),eq⟩
  rw [card_image_of_injective _ path.1,Nat.two_mul]
  exact count

theorem Face.count (A : Face r n a x y P) :
    ∃ U : Finset (Cell (3*r+1) n), (∀ p, p ∈ U ↔ p ∈ band r n ∧ family r (coords p)=a) ∧
      P.n+1=2*U.card := by
  have left : Band r P.first := by rw [A.src]; exact A.first
  have right : Band r P.last := by rw [A.dst]; exact A.last
  obtain ⟨U,mem,count⟩ := trail_count (n:=n) ⟨A.inside,A.jumps⟩ left right A.side
  refine ⟨U,?_,count⟩
  intro p
  rw [mem]
  exact ⟨fun h => ⟨h.1,A.side h.2⟩,
    fun h => ⟨h.1,A.marks _ (bounded p) ((mem_band p).mp h.1) h.2⟩⟩

theorem Face.total (A : Face r n 0 x y P) (B : Face r n 1 z w Q) :
    P.n+Q.n+2=2*(r+1)*n := by
  obtain ⟨U,u,c⟩ := A.count
  obtain ⟨V,v,d⟩ := B.count
  have all : U ∪ V=band r n := by
    ext p
    rw [mem_union,u,v]
    have b := family_lt r (coords p)
    have either : family r (coords p)=0 ∨ family r (coords p)=1 := by omega
    tauto
  have none : U ∩ V=∅ := by
    apply eq_empty_of_forall_notMem
    intro p h
    rw [mem_inter,u,v] at h
    have bad : (0 : ℕ)=1 := h.1.2.symm.trans h.2.2
    omega
  have count := card_union_add_card_inter U V
  rw [all,none,card_empty,Nat.add_zero,band_card] at count
  rw [Nat.mul_assoc]
  omega

theorem panel_close (hr : 3≤r) (hn : 3*r+1≤n)
    (A : Panel r n 0 x y) (B : Panel r n 1 z w) (xy : Jump r y z) (zw : Jump r w x) :
    ClosedAt r (3*r+1) n (2*(r+1)*n-2) := by
  obtain ⟨T,F⟩ := A
  obtain ⟨S,G⟩ := B
  have apart : T.Apart S := by
    intro p u v
    have bad : (0 : ℕ)=1 := (F.side u).symm.trans (G.side v)
    omega
  have loop : Loop r n (T.cat S apart) := by
    constructor
    · intro p h
      rw [Trace.cat_has] at h
      exact h.elim (fun j => F.inside j) (fun j => G.inside j)
    intro p q h
    rw [Trace.cat_edge,F.src,F.dst,G.src,G.dst] at h
    rcases h with e | e | e | e
    · exact F.jumps e
    · exact G.jumps e
    · exact e.use jump_symm xy
    exact e.use jump_symm (jump_symm zw)
  have size := F.total G
  have big := Nat.mul_le_mul_right n (show 1≤2*(r+1) by omega)
  rw [Nat.one_mul] at big
  apply read_loop loop
  · change _=T.n+S.n
    omega
  omega

end Thin.Cord
