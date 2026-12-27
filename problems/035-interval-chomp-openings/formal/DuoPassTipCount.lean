import DuoPassTipGuard
import CrossShore
namespace Screen.DuoPass.Opening
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

theorem mirror (s : Bounds a c k m) : Reflect a c m :=
  fun h=>Narrow.Shore.Lower.mirror s h (Narrow.Shore.shells s)

theorem looseLaw (s : Params a c r m) (l : 10≤m) (w : 3*m≤r)
    (v : Screen.slot m i) (h : 4≤i) :
    Loss a c off (board a c i i 1 i nil nil) :=
  empty s l w v h (mirror (bounds s l w))

namespace Tip

theorem align (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2)
    (q : ∀ z, 4*a+2≤z → z≤5*a →
      (P z ↔ z≠4*a+i ∧ z≠4*a+2 ∧ z≠5*a-m+i))
    (j) (l : 2≤j) (u : j≤m) :
    pop P (4*a+2) (4*a+j)%2=0 ∨ pop P (4*a+k+j+1) (5*a+1)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases b : j=2
  · left;rw [pop0 (by intros;omega)]
  rw [Gap.add P (by omega : 4*a+2≤4*a+3) (by omega),
      pop0 (by intro z l u p;have :=(q _ l (by omega)).mp p;omega),Nat.zero_add]
  by_cases v : j≤i
  · rw [popfull (by intro z l u;exact (q _ (by omega) (by omega)).mpr (by omega))]
    have e:=popDrop (P:=fun _=>True) (Q:=P) (x:=5*a-m+i)
      (by omega : 4*a+k+j+1≤5*a-m+i) (by omega : 5*a-m+i<5*a+1) trivial (by
        intro z l u;rw [q _ (by omega) (by omega),true_and];omega)
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at e;omega
  rw [popfull (l:=4*a+k+j+1) (by intro z l u;exact (q _ (by omega) (by omega)).mpr (by omega))]
  have e:=popDrop (P:=fun _=>True) (Q:=P) (x:=4*a+i)
    (by omega : 4*a+3≤4*a+i) (by omega : 4*a+i<4*a+j) trivial (by
      intro z l u;rw [q _ (by omega) (by omega),true_and];omega)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at e;omega

theorem total (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2)
    (q : ∀ z, 4*a+2≤z → z≤5*a → (P z ↔ z≠4*a+i ∧ z≠x ∧ z≠y))
    (l : 4*a+2≤x) (u : 4*a+2≤y) (ne : x≠y) (d : x≠4*a+i) (e : y≠4*a+i)
    (v : x≤5*a ↔ y≤5*a) : pop P (4*a+2) (5*a+1)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let W:Board:= fun z=>z≠4*a+i
  have b:=popDrop (P:=fun _=>True) (Q:=W) (x:=4*a+i)
    (by omega : 4*a+2≤4*a+i) (by omega : 4*a+i<5*a+1) trivial (by intro z l u;simp [W])
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at b
  by_cases t : x≤5*a
  · let Z:Board:=fun z=>W z ∧ z≠x
    have c:=popDrop (P:=W) (Q:=Z) l (by omega : x<5*a+1) d (by intros;rfl)
    have f:=popDrop (P:=Z) (Q:=P) u (by omega : y<5*a+1) ⟨e,Ne.symm ne⟩ (by
      intro z l u;rw [q _ l (by omega),and_assoc])
    omega
  rw [popEq (Q:=W) (by intro z l u;rw [q _ l (by omega)];unfold W;omega)]
  omega

#print axioms looseLaw
#print axioms align
#print axioms total
end Tip
end
end Screen.DuoPass.Opening
