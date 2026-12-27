import CrestPassFourDry
import DuoPassLeafB
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast Layers
open FifthHigh Dawn
variable {a c k m i j : Nat} {P : Board}
set_option maxHeartbeats 1600000

theorem lane45 (s : Bounds a c k m) (h : Desk a c 1 P) (l : 4≤j) (u : j≤5) (x : ∀ t,3≤t → t≤4 → ¬P (4*a+t))
    (w : j<i) (b : i<a) : Band a c k i j (duo a c P (3*a+i) (3*a+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (3*a+i) (3*a+j)
  have f : Room a c (3*a) P:=⟨h.f.toReady,fun x l u=>h.f.haveAt _ l (by omega)⟩
  have r : Rail a c k R:=by
    refine ⟨kept s.toSize f (by omega) (by omega),
      ⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨(h.small _ (by omega)).mpr rfl,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro x p v
    have :=h.stop _ p.1.1;have :=p.2;unfold D at this
    obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le v
    by_cases b : y<3
    · have :=(h.small y b).mp p.1.1;omega
    have : ¬(3≤y ∧ y≤4) := fun g=>x _ g.1 g.2 p.1.1
    omega
  have low (t) (d : 1≤t) (e : t<a) : R (3*a+t) ↔ t≠j ∧ t≠i := by
    unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  refine ⟨r,low,?_⟩
  change hs a R%2=1
  unfold hs
  rw [grow _ (by omega),bit1 (show hole a R a by intro p;have :=r.top _ p (by omega);omega),
    Incline.double (i:=j) (x:=i) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro t l u;rw [CrestPass.hole,low _ l u];omega)]


theorem leafH (s : Bounds a c k m) (h : Desk a c 1 P)
    (x : ∀ t,3≤t→t≤4→¬P (4*a+t)) (y3 : ¬P (4*a+k+3)) (_ym : ¬P (5*a-1))
    (y : P (4*a+k+4) ∨ P (4*a+k+5)) (_e : pop P (4*a+k+3) (5*a)%2=1)
    (lo : 4≤j) (hi : j<m) (ev : j%2=0) (d : pop P (4*a+k+3) (4*a+k+j)%2=0) :
    ¬goodAt a c off P (3*a+(k+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rintro ⟨p,w⟩
  apply (Interval.recursion.mp w).2
  by_cases z : j=4
  · subst j
    exact ⟨3*a+5,⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
      Quad.dry s (lane45 s h (by omega) (by omega) x (by omega) (by omega))⟩
  obtain ⟨i,g,b,r⟩ : ∃ i, (i=4 ∨ i=5) ∧ P (4*a+k+i) ∧
      (∀ t, 4*a+k+3≤t → t<4*a+k+i → ¬P t) := by
    by_cases v : P (4*a+k+4)
    · exact ⟨4,.inl rfl,v,by intro t l u;rw [show t=4*a+k+3 by omega];exact y3⟩
    refine ⟨5,.inr rfl,y.resolve_left v,?_⟩
    intro t l u;rcases (by omega : t=4*a+k+3 ∨ t=4*a+k+4) with rfl|rfl <;> assumption
  refine ⟨3*a+i,⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    Quad.even s (lane45 s h (by omega) (by omega) x (by omega) (by omega)) lo hi ev g ?_⟩
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),grow _ (by omega),
    pop0 r,bit1 b] at d
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),
    Rim.popAdd _ (l:=4*a+k+i+1) (j:=4*a+k+j) (by omega) (by omega),
    pop0 (by intro t l u p;exact p.2 (by unfold D;omega)),
    pop0 (l:=4*a+k+j) (by intro t l u p;exact p.1.2 (by unfold D;omega)),
    Nat.zero_add,Nat.add_zero,popEq (Q:=P) (by
      intro t l u;exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  omega

theorem leaf (s : Bounds a c k m) (h : Desk a c 1 P)
    (x : ∀ t,3≤t→t≤4→¬P (4*a+t)) (y3 : ¬P (4*a+k+3)) (ym : ¬P (5*a-1))
    (y : P (4*a+k+4) ∨ P (4*a+k+5)) (e : pop P (4*a+k+3) (5*a)%2=1) : Loss a c off P :=
  leafOf s (fun {_} {_}=>leafH s) h x y3 ym y e

#print axioms leaf
end Screen.DuoPass.Film
