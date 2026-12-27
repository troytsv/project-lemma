module

public import Lemma034.GardenWalls

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
theorem layout.size (w : layout S U W E F) (u : apart W E) (v : apart W F)
    (z : apart E F) (N : Nat) :
    num N (High S U)=num N W+num N E+num N F := by
  have a : apart W (un E F) := fun i d e => e.elim (u _ d) (v _ d)
  rw [Nat.add_assoc, add2 z (C:=un E F) (fun _ => Iff.rfl)]
  exact (add2 a w N).symm

theorem apart.clip (k : apart A B) (x : Nat) : apart (remove S A x) (remove S B x) :=
  fun i a b => k i a.1 b.1

theorem apart.sub (k : apart A B) (y : subset C B) : apart A C :=
  fun i a b => k i a (y i b)

namespace Stand
variable (v : Stand S U W C D E F N)
include v

theorem step (q : Pattern S W C D N) (g : Numerical S m) (a : low S U p)
    (s : underTop S W p) (b : num N (low S U)%2=0 ∨ num N E%2=1 ∧ num N F%2=1) :
    ¬Losing S (remove S U p) := by
  have d := v.d.cut g p
  have r := v.r.cut p
  rcases q.wall p ⟨a.1,s⟩ with ⟨x,w,c,f,h⟩ | ⟨i,j,c,f,y,t⟩ | ⟨c,f,h⟩
  · have e : remove S W p=(fun z => W z ∧ z≠x) := by
      funext z
      exact propext ⟨fun k => ⟨k.1,fun l => k.2 ((h z k.1).mpr l)⟩,
        fun k => ⟨k.1,fun l => k.2 ((h z k.1).mp l)⟩⟩
    have k := v.h.cut p
    rw [e,(c.sub v.c).eq,(f.sub v.f).eq] at k
    exact q.repair.use g d r w k v.c v.f
  · obtain ⟨o,u,z⟩ := y
    have k := v.h.cut p
    have common : Over S (remove S U p) o := by
      intro l w n
      apply z l
      exact ((k l).mp ⟨w,n⟩).imp id fun hv =>
        hv.imp (fun h => v.c l h.1) (fun h => v.f l h.1)
    intro l
    obtain ⟨ev,both⟩ := (one_layer g d u common r).mp l
    have := v.d.lost g a
    have h := b.resolve_left (by omega)
    have n := k.size ((q.wc.sub v.c).clip p) ((q.wd.sub v.f).clip p)
      (((q.cd.sub v.f).symm.sub v.c).symm.clip p) N
    have ce := c.count v.c h.1
    have fe := f.count v.f h.2
    omega
  have left := wipe v.h (c.sub v.c) (f.sub v.f)
  exact h.elim (Mixed.use g d r left) (Adjust.use g d r left)

theorem roof (q : Pattern S W C D N) (g : Numerical S m) (w : W x) :
    ¬Losing S (remove S U x) := by
  have a := v.h.w x w
  apply q.repair.use g (v.d.cut g x) (v.r.cut x) w _ v.c v.f
  intro i
  rw [upper_minus g v.r a,v.h]
  exact ⟨fun h => h.1.imp (fun t => ⟨t,h.2⟩) id, by
    rintro (⟨l,r⟩|t)
    · exact ⟨.inl l,r⟩
    refine ⟨.inr t,?_⟩
    rintro rfl
    exact t.elim (q.wc.sub v.c _ w) (q.wd.sub v.f _ w)⟩

end Stand

end Chomp.Garden
