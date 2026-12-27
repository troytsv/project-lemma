module

public import Lemma034.PanelSides

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

namespace Panels
variable (v : Panels S m N D R)
include v

theorem cone (d : Down S U N) (l : low S U m)
    (e : num N (low S U)%2=0) (u : boundedBy S m U R b) :
    Tested S m U := by
  have g := v.rail.g
  obtain ⟨p,a⟩ := v.nonempty (!b)
  have o := v.cover a d (fun i z => v.disjoint b i (u i z.1) z.2)
  have := d.lost g l
  exact o.flat_below g (v.valid _ _ a).1 (d.cut g _) (by omega)

theorem test (d : Down S U N) (l : low S U m)
    (e : num N (low S U)%2=0)
    (u : num N (side S m U R b)%2=0) : Tested S m U := by
  have g := v.rail.g
  obtain ⟨p,a⟩ := v.nonempty b
  obtain ⟨q,t⟩ := v.nonempty (!b)
  obtain ⟨ap,ne⟩ := v.valid _ _ a
  by_cases mem : U p
  · have alive := (low_cut g g.basic U p).mpr ⟨⟨ap,mem⟩,ne⟩
    have dst := v.cover t (d.cut g p)
      (fun i z => v.disjoint b i (v.limited a d i z.1) z.2)
    rw [exchange_moves] at dst
    have dl := d.cut g m
    have rows := shallow g (dl.cut g p) v.cap
    have low1 := d.lost g l
    have low2 := dl.lost g alive
    intro w
    apply losing_excludes w p ⟨alive.2,ap.1.2⟩
    rw [one_layer g (dl.cut g p) (v.valid _ _ t).1 dst rows]
    have high2 := counted (N:=N) (fun i _ => v.after_panel d a i)
    unfold Cut at high2
    omega
  apply v.cone d l e (b:=b)
  intro i r
  exact (v.miss _ _ a i (r.orig d)).mp fun w => mem (d.pred ap.1.1 r.1.1.1 w)

theorem stable (d : Down S U N) (l : low S U m)
    (e : num N (low S U)%2=0)
    (a : ∃ i, special S m U i) :
    ∃ i, special S m U i ∧ Tested S m (remove S U i) := by
  have g := v.rail.g
  have row := shallow g d v.cap
  have test_one {i : Nat} (x : special S m U i) (b : Bool)
      (r : num N (side S m (remove S U i) R b)%2=0) :
      Tested S m (remove S U i) := v.test (d.cut g i)
        (by rw [lower_unchanged g d x.1];exact l)
        (by rw [lower_unchanged g d x.1];exact e) r
  by_cases odd : ∃ b, num N (side S m U R b)%2=1
  · obtain ⟨b,o⟩ := odd
    obtain ⟨i,_,h⟩ := Fan.nonempty (show num N (side S m U R b)≠0 by omega)
    refine ⟨i,h.1,test_one h.1 b ?_⟩
    have q := take_one (V:=side S m (remove S U i) R b) (d.bd h.1.1.1.1) h
      fun j _ => by
        rw [side,special,upper_minus g row h.1.1]
        exact ⟨fun v => ⟨⟨⟨v.1.1.1,v.1.2⟩,v.2⟩,v.1.1.2⟩,
          fun v => ⟨⟨⟨v.1.1.1,v.2⟩,v.1.1.2⟩,v.1.2⟩⟩
    omega
  obtain ⟨i,x⟩ := a
  have miss : ∃ b, ¬R b i := by
    by_cases h : R true i
    · exact ⟨false,v.disjoint _ _ h⟩
    exact ⟨true,h⟩
  obtain ⟨b,h⟩ := miss
  refine ⟨i,x,test_one x b ?_⟩
  have eq : num N (side S m (remove S U i) R b) = num N (side S m U R b) := by
    apply counted
    intro j _
    rw [side,special,upper_minus g row x.1]
    exact ⟨fun v => ⟨⟨v.1.1.1,v.1.2⟩,v.2⟩,
      fun v => ⟨⟨⟨v.1.1,fun r => h (r ▸ v.2)⟩,v.1.2⟩,v.2⟩⟩
  have ne : num N (side S m U R b)%2≠1 := fun t => odd ⟨b,t⟩
  omega

end Panels

end Chomp.Fence
