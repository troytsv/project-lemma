import GapPassRailBase
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Rail
variable (s : Bounds a c k n) (p : Form a c n i j P)
include s p

theorem Form.fall (l:2≤x) (u:x<n) (w:P (3*a+x)) (cutting:j=0 → x=2) :
    Answer a c P (3*a+x) (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have a₀ := (p.q _ (by omega)).mp w
  let T:=duo a c P (3*a+x) (5*a+1)
  have q (z) (e:z≤a) : T (3*a+z) ↔ z≠i ∧ z≠n ∧ (j=0 ∨ (z≠2 ∧ z≠j)) ∧ z≠x := by
    unfold T duo cut D;rw [p.q _ e];omega
  refine ⟨w,⟨p.t,by unfold D;omega⟩,stable (P:=T) s (v:=false)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
      (q 0 (by omega)).mpr (by omega),(q 1 (by omega)).mpr (by omega),
      mt (q 2 (by omega)).mp (by omega),mt (q n (by omega)).mp (by omega),
      fun _ l u=>(q _ (by omega)).mpr (by omega),by simp,?_,?_⟩⟩
  · have e:=Form.evenQ s p
    unfold Narrow.even at e
    rw [Rim.popAdd _ (j:=3) (by omega) (by omega),
        Rim.popAdd _ (l:=3) (j:=n) (by omega) (by omega),
        popSingle (l:=n) (x:=n) (by omega) (by omega) (mt (p.q _ (by omega)).mp (by omega))
          (by intro z b d r;apply Classical.byContradiction;intro h;exact r ((p.q _ (by omega)).mpr (by omega)))] at e
    have z:=Narrow.sumPop (row a P) 3 n
    change pop (CrestPass.hole a P) _ _ + _ = _ at z
    change _=0
    by_cases t:j=0
    · rw [pop0 (r:=3) (by intro z b d r;exact r ((p.q _ (by omega)).mpr (by omega)))] at e
      rw [popEq (Q:=row a P) (by intro z b d;unfold row;rw [q _ (by omega),p.q _ (by omega)];omega)]
      omega
    rw [popSingle (r:=3) (x:=2) (by omega) (by omega) (mt (p.q _ (by omega)).mp (by omega))
      (by intro j l u d;apply Classical.byContradiction;intro y;exact d ((p.q _ (by omega)).mpr (by omega)))] at e
    have d:=popDrop (P:=row a P) (Q:=row a T) (show 3≤x by omega) u w (by
      intro z b d;unfold row;rw [q _ (by omega),p.q _ (by omega)];omega)
    omega
  intro z
  simp only [Bool.false_eq_true,and_false,or_false]
  constructor
  · intro d
    have t:=p.hi _ d.1.1;have r:=d.1.2;have h:=d.2;unfold D at r h;omega
  intro h
  have d:P (4*a+z):=by
    have : z=0 ∨ z=1 ∨ z=a:=by omega
    rcases this with rfl|rfl|eq
    · rw [show 4*a+0=3*a+a by omega];exact (p.q _ (by omega)).mpr (by omega)
    · exact p.x
    rw [eq,show 4*a+a=5*a by omega];exact p.b
  exact ⟨⟨d,by unfold D;omega⟩,by unfold D;omega⟩

theorem Form.slide (h:j=0) (l:3≤x) (u:x<n) (w:P (3*a+x)) :
    Form a c n i x (duo a c P (3*a+x) (3*a+2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have a₀ := (p.q _ (by omega)).mp w
  have d (z) (q:duo a c P (3*a+x) (3*a+2) z) :
      z≤4*a+1 ∨ 5*a≤z ∧ z≤5*a+1 := by
    have :=(p.hi _ q.1.1).1;have :=q.2;unfold D at this;omega
  refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,?_,
    ⟨⟨p.x,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨p.b,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨p.t,by unfold D;omega⟩,by unfold D;omega⟩,
    fun z q=>⟨(p.hi _ q.1.1).1,.inr (d _ q)⟩,?_,?_⟩
  · intro z t;unfold duo cut D;rw [p.q _ t];omega
  · rw [pop0 (by intro z l r q;have :=d _ q;omega)]
  rw [pop0 (by intro z l r q;have :=d _ q;omega)]

#print axioms Form.fall
#print axioms Form.slide
end Rail
end
end Screen.Coast.GapPass
