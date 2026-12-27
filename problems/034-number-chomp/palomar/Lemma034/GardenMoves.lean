module

public import Lemma034.GardenGame

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
variable {X M : Pool} {f : Nat → Nat}
namespace Deck
variable (d : Deck S V W C D X M N f)
include d

theorem base : Flow S V V W C D C M N f :=
  ⟨d.frame,fun _ => id,d.first,fun p k _ => (d.extra _ (d.twins p k).1).1.2⟩

theorem initial : live V X=X := by
  funext i
  exact propext ⟨And.left,fun h => ⟨h,(d.vars _ h).1.2⟩⟩

theorem see (a : live U X x) : low S U x := ⟨(d.vars x a.1).1.1,a.2⟩

theorem read (g : Numerical S m) (s : safe S x) :
    live (remove S U x) X=gone (live U X) x := by
  funext i
  apply propext
  exact ⟨fun q => ⟨⟨q.1,q.2.1⟩,fun t => q.2.2 (t.symm ▸ refl g x)⟩,
    fun q => ⟨q.1.1,q.1.2,fun t => q.2 (under (d.vars _ q.1.1).1.1 s t)⟩⟩

theorem push (g : Numerical S m) (r : Flow S U V W C D E M N f)
    (a : X x) (o : num N (remove S E x)%2=1) :
    Flow S (remove S U x) V W C D (remove S E x) M N f := by
  obtain ⟨w,b,c⟩ := d.vars _ a
  refine ⟨r.mark.dry g _ b.n c.n,fun i h => r.inc i h.1,o,?_⟩
  intro p k t
  have m' := d.extra _ (d.twins _ k).1
  exact ⟨r.mates p k t.1,fun v => m'.2.1 ((under m'.1.1 w.1.1 v).symm ▸ a)⟩

theorem unchanged (g : Numerical S m) (a : M x) :
    live (remove S U x) X=live U X := by
  rw [d.read g (d.extra _ a).1.1.1]
  funext i
  exact propext ⟨And.left,fun v => ⟨v,fun e => (d.extra _ a).2.1 (e ▸ v.1)⟩⟩

theorem sift (g : Numerical S m) (v : Stand S U W C D E D N)
    (s : subset U V) (o : num N E%2=1) (a : safe U x) (h : Losing S (remove S U x)) :
    (live U X x ∧ num N (remove S E x)%2=1) ∨ (M x ∧ Spare S U x) := by
  obtain ⟨u,b,t,w⟩ := v.exact g d.site o d.other a h
  by_cases e : X x
  · exact .inl ⟨⟨e,u.2⟩,t⟩
  rcases d.exhaust _ ⟨u.1,s _ u.2⟩ b e with c|f'|k
  · have := (c.sub v.c).null (N:=N);omega
  · have := f'.null (N:=N);omega
  have r := (d.extra _ k).2.2.2
  exact .inr ⟨k,v.spare u b
    (r.1.idle v.c (fun _ i => v.d.bd (v.h.e _ i).1.1) o t)
    (r.2.idle v.f (fun _ i => v.d.bd (v.h.f _ i).1.1) d.other w)⟩

theorem mate (r : Flow S U V W C D E M N f) (a : M x) (p : Spare S U x) :
    Spare S U (f x) := by
  obtain ⟨b,_,_,c⟩ := d.twins _ a
  obtain ⟨l,_,v,_⟩ := d.extra _ b
  refine r.mark.spare ⟨l.1,r.mates _ a p.1.2⟩ v.n ?_ ?_
  · intro i h e
    exact (r.mark.h.e i h).2 ((p.2 i (r.mark.h.e i h).1
      ((c _ (.inl (r.mark.c i h))).mpr e)).symm ▸ p.1.1)
  intro i h e
  exact (r.mark.h.f i h).2 ((p.2 i (r.mark.h.f i h).1
    ((c _ (.inr h)).mpr e)).symm ▸ p.1.1)

end Deck

end Chomp.Garden
