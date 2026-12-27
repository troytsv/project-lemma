module

public import Lemma034.GardenCentral

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
theorem Stand.exact (v : Stand S U W C D E F N)
    (g : Numerical S m) (q : Pattern S W C D N)
    (a : num N E%2=1) (b : num N F%2=1)
    (u : safe U x) (l : Losing S (remove S U x)) :
    low S U x ∧ ¬underTop S W x ∧
    num N (remove S E x)%2=1 ∧ num N (remove S F x)%2=1 := by
  by_cases w : Atom S x
  · have r : low S U x := ⟨w,u.1⟩
    have e : ¬underTop S W x := fun h => v.step q g r h (.inr ⟨a,b⟩) l
    refine ⟨r,e,?_⟩
    by_cases f : underTop S E x
    · have j := stay (q.sides x w e ⟨f.choose,v.c _ f.choose_spec.1,f.choose_spec.2⟩) v.f
      rw [nocut j]
      by_cases h : num N (remove S E x)%2=0
      · have := (partly (v.dry g x e j) g q (.inl h)).mp l
        omega
      omega
    rw [nocut f]
    by_cases h : num N (remove S F x)%2=0
    · have := (partly (v.swap.dry g x e f).swap g q (.inr h)).mp l
      omega
    omega
  rcases (v.h x).mp ⟨u,w⟩ with h|h|h
  · exact False.elim (v.roof q g h l)
  · have := target_move g v.d v.r v.h.e h
    have := (partly (v.upper g q.wc q.cd h) g q (.inl (by omega))).mp l
    omega
  have := target_move g v.d v.r v.h.f h
  have := (partly (v.swap.upper g q.wd q.cd.symm h).swap g q (.inr (by omega))).mp l
  omega

def plain (S U : Pool) (p : Nat) :=
  ∀ i j, U i → U j → above S p i → above S p j → i=j

theorem plain.idle (v : plain S C p) (t : subset E C) (w : ∀ i, E i → i<N)
    (b : num N E%2=1) (d : num N (remove S E p)%2=1) :
    ignores S E p := by
  intro i a e
  have eq := take_one (V:=remove S E p) (w _ a) a fun j _ =>
    ⟨fun k => ⟨k.1,fun h => k.2 (h.symm ▸ e)⟩,
      fun k => ⟨k.1,fun z => k.2 (v _ _ (t j k.1) (t i a) z e)⟩⟩
  omega

theorem Stand.spare (v : Stand S U W C D E F N) (a : low S U x)
    (b : ¬underTop S W x) (c : ignores S E x) (d : ignores S F x) : Spare S U x := by
  refine ⟨a,?_⟩
  intro i t h
  by_cases z : Atom S i
  · exact under z a.1.1 h
  rcases (v.h _).mp ⟨t,z⟩ with r|r|r
  · exact False.elim (b ⟨i,r,h⟩)
  · exact False.elim (c _ r h)
  exact False.elim (d _ r h)

theorem Stand.keep (v : Stand S U W C D E F N) (g : Numerical S m)
    (p : Spare S U x) : Stand S (remove S U x) W C D E F N := by
  have j : ∀ i, High S U i → ¬above S x i :=
    fun i h t => h.2 ((p.2 _ h.1 t).symm ▸ p.1.1)
  refine ⟨v.d.cut g x,v.r.cut x,?_,v.c,v.f⟩
  intro i
  rw [high_after,←v.h]
  exact ⟨And.left,fun h => ⟨h,j _ h⟩⟩

end Chomp.Garden
