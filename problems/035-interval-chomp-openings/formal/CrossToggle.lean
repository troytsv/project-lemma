import CrossRim
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open Screen.DuoPass Screen.DuoPass.FifthHigh

/-- A move deleting the last two possible cells cannot tell whether a
    pair there has been toggled. This removes the endpoint restriction. -/
theorem RimRow.switch (s : Bounds a c k n) (h:RimRow a c k n i P)
    (b : P (5*a)) (u:x<4*a) (l : x<3*a ∨ 3*a+n<x) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.l;have :=h.u
  have e:=h.e
  rw [grow _ (by omega),bit1 b] at e
  obtain ⟨t,d,r,_⟩:=popPoint (show pop P (4*a+k+i+1) (5*a)≠0 by omega)
  let V : Board := fun z=>if z=5*a-1 then ¬P z else P z ∧ 4*a+k+i<z ∧ z<5*a
  have w : inside (4*a+k+i+1) (5*a) V := by
    intro z g;unfold V at g;split at g
    · omega
    exact g.2
  have ev : pop V (4*a+k+i+1) (5*a)%2=0 := by
    have v : bit V (5*a-1) + bit P (5*a-1)=1 := by
      unfold bit V
      rw [ite_eq_left rfl]
      split <;> first | omega | (split <;> first | omega | contradiction)
    have eq : pop V (4*a+k+i+1) (5*a-1)=pop P (4*a+k+i+1) (5*a-1):=by
      apply popEq
      intro z l r
      unfold V
      rw [ite_eq_right (by omega)]
      exact and_iff_left (by omega)
    have pv:=grow V (by omega : 4*a+k+i+1≤5*a-1)
    have pp:=grow P (by omega : 4*a+k+i+1≤5*a-1)
    rw [show 5*a-1+1=5*a by omega] at pv pp;omega
  have r:=Y.rise s (h.core s) w ev
  have eq:cut a c (augment (GapPass.short a P) V) x=cut a c P x := by
    funext z;apply propext
    have g (d : ¬D a c x z) : z≠5*a-1 ∧ z≠5*a := by unfold D at d;omega
    constructor
    · rintro ⟨p,v⟩
      refine ⟨?_,v⟩
      rcases p with p|p
      · exact p.1
      unfold V at p;rw [ite_eq_right (g v).1] at p;exact p.1
    rintro ⟨p,v⟩
    refine ⟨?_,v⟩
    rcases h.top _ p with w|w
    · exact .inl ⟨p,w⟩
    right
    unfold V
    rw [ite_eq_right (g v).1];have :=g v;exact ⟨p,by omega⟩
  rintro ⟨p,d⟩
  exact (recursion.mp r).2 ⟨x,.inl ⟨p,by omega⟩,by rwa [eq]⟩

theorem RimRow.atTop (s : Bounds a c k n) (h:RimRow a c k n i P) :
    ¬goodAt a c off P (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.l;have :=h.u
  rintro ⟨p,d⟩
  have pay : pop (CrestPass.hole a P) 1 (a+1)=2 := by
    rw [Rim.popAdd _ (j:=i) (by omega) (by omega),
      popSingle (x:=1) (by omega) (by omega) (mt (h.q _ (by omega)).mp (by omega)),
      popSingle (x:=i) (by omega) (by omega) (mt (h.q _ (by omega)).mp (by omega))]
    all_goals intro z _ _ g;unfold CrestPass.hole at g;rw [h.q _ (by omega)] at g;omega
  have hv:=Narrow.toggle (a:=a) (by omega) (by omega) p c
  refine strikeFull (P:=cut a c P (4*a)) s ⟨h.f.toReady.keep s.toSize (by omega),
    fun z e w=>⟨h.f.haveAt _ e w,by unfold D;omega⟩⟩
    ⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩
    (fun p=>((h.q _ (by omega)).mp p.1).1 rfl)
    (fun z _ _=>⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩)
    ?_ (by omega) (fun t _ _=>⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩)
    ⟨i,h.l,h.u,fun p=>((h.q _ (by omega)).mp p.1).2 rfl⟩ d
  intro z p e
  have :=h.top _ p.1;have v:=p.2;unfold D at v;omega

#print axioms RimRow.switch
#print axioms RimRow.atTop

end
end Screen.Coast.Cross
