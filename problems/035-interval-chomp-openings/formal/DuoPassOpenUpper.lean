import DuoPassOpenArc
import DuoPassShore
namespace Screen.DuoPass.Opening
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

def Reflect (a c m : Nat) : Prop :=
 ∀ {P : Board}, Narrow.Shore.Lower a c P →
   (∀ z,2≤z → z≤m → P (4*a+z) → (∀ r,2≤r → r<z → ¬P (4*a+r)) → z%2=0) →
   pop P (4*a+2) (5*a+1)%2=0 → Loss a c off P

theorem high (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2) (g : Reflect a c m)
    (l : 4*a+3≤x) (u : x<5*a) (b : x≠4*a+i) :
    Loss a c off (duo a c (ground a c i) x (4*a+1)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  let R:=duo a c (ground a c i) x (4*a+1)
  have p : R (4*a+2) := ⟨⟨⟨by omega,phys s (by omega),by omega⟩,by unfold D;omega⟩,by unfold D;omega⟩
  refine g (P:=R) ⟨kept s.toSize (room s il) (by omega) (by omega),
    fun z l u=>⟨⟨⟨by omega,phys s (by omega),by omega⟩,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩ ?_ ?_
  · intro z q;have :=q.1.1.1;have :=q.2;unfold D at this;omega
  · intro z l u _ m
    by_cases d:z=2
    · omega
    exact False.elim (m 2 (by omega) (by omega) p)
  let Q:Board:=fun z=>z≠4*a+i
  have a' :=popDrop (P:=fun _=>True) (Q:=Q) (x:=4*a+i)
    (by omega : 4*a+2≤4*a+i) (by omega : 4*a+i<5*a) trivial (by intro z l u;simp [Q])
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at a'
  have b':=popDrop (P:=Q) (Q:=R) (by omega : 4*a+2≤x) u b (by
    intro z l u;unfold R Q duo cut ground D;rw [and_iff_right (phys s (by omega : 2*a≤z))];omega)
  rw [grow _ (by omega),bit0 (show ¬R (5*a) by intro p;have :=p.1.1.1;omega)]
  omega

theorem exits (s : Params a c r m) (l : 10≤m) (w : 3*m≤r) (il : 4≤i) (iu : i≤m-2)
    (x : Nat) (b : 4*a-m≤x) (u : x≤4*a) : ¬Loss a c off (cut a c (ground a c i) x) := by
  have sz:=bounds s l w
  have :=sz.sum;have :=sz.offset;have :=sz.w;have :=sz.e
  intro g;apply (recursion.mp g).2
  by_cases d : x=4*a
  · subst x
    refine ⟨4*a+2,⟨⟨by omega,phys sz (by omega),by omega⟩,by unfold D;omega⟩,?_⟩
    have y:=middle sz il iu;rw [swapped] at y;exact y
  by_cases e : x=4*a-1
  · subst x
    exact ⟨3*a+1,⟨⟨by omega,phys sz (by omega),by omega⟩,by unfold D;omega⟩,endPoint s l w il iu⟩
  refine ⟨3*a+m,⟨⟨by omega,phys sz (by omega),by omega⟩,by unfold D;omega⟩,?_⟩
  have z:=simple sz il iu (by omega : 1≤m) (by omega) (by omega : m<x-3*a) (by omega) (.inr rfl) (.inl rfl)
  rw [show 3*a+(x-3*a)=x by omega,swapped] at z;exact z

#print axioms exits
#print axioms high
end
end Screen.DuoPass.Opening
