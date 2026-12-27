import DuoPassJY
import DuoPassJX
import DuoPassJEven
import DuoPassJNeighbor
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem loss (s : Bounds a c k m) (lift : Narrow.NoX a c k m) (b : Light a c k m)
    (g : Position a c k m j t P) : Loss a c off P := by
  suffices ∀ n, ∀ {W t}, Position a c k m j t W → block a W ≤ n → Loss a c off W from
    this _ g (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W t h v
    have :=h.l
    apply recursion.mpr
    refine ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases l : x≤3*a
    · exact h.lower s x l ⟨p,d⟩
    rcases h.top x p with u|u|u
    · obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      by_cases y : z=1
      · subst z;exact h.noOne s b ⟨p,d⟩
      by_cases e : pop (cut a c W (3*a+z)) (4*a+k+3) (5*a)%2=0
      · exact h.onEven s lift (by omega) (by omega) e ⟨p,d⟩
      obtain ⟨i,q,r⟩:= h.neighbor s (by omega) (by omega) p (by omega)
      apply (recursion.mp d).2
      refine ⟨3*a+i,q,?_⟩
      rcases r with t|⟨⟨j,r⟩,a'⟩
      · exact t
      exact ih _ (by omega : block a (duo a c W (3*a+z) (3*a+i))<n) r (Nat.le_refl _)
    · exact h.onX s u.1 u.2.1 ⟨p,d⟩
    exact h.noY s b (by omega) u.2 ⟨p,d⟩

theorem puncturePosition (s : Bounds a c k m) (l : 3≤j) (u : j<m) (o : j%2=1) :
    Position a c k m j (j-1) (puncture a c 2 j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  let R:=puncture a c 2 j
  have g : Room a c (3*a) (ground a c 2) := by
    apply frontRoom s.region (by omega)
    refine ⟨fun _ p=>p.2.1,fun _ l p=>⟨by omega,p,by omega⟩,?_⟩
    rintro y ⟨e,_,q⟩ x p d
    unfold D at d;exact ⟨by omega,p,by omega⟩
  have f : Room a c (3*a) R := ⟨g.toReady.keep s.toSize (by omega),
    fun x v b=>⟨g.haveAt _ v b,by unfold D;omega⟩⟩
  have q (x) (h : 2*a≤x) (v : x<5*a) :
      R x ↔ x≠4*a+2 ∧ x≠3*a+j ∧ (x<4*a+j ∨ 4*a+k+j<x) := by
    have h' : Physical.Board a c x := by
      rw [show x=2*a+(x-2*a) by omega];exact fullAfter s.region (by omega) _
    unfold R puncture cut ground D;rw [and_iff_right v,and_iff_right h'];omega
  have fr : Frame a k m j R := by
    refine ⟨l,u,o,?_,?_,?_,?_,?_,?_⟩
    · rw [q _ (by omega) (by omega)];omega
    · rw [q _ (by omega) (by omega)];omega
    · rw [q _ (by omega) (by omega)];omega
    · intro z l u e d;rw [q _ (by omega) (by omega),q _ (by omega) (by omega)];omega
    · intro z l u e;rw [q _ (by omega) (by omega),q _ (by omega) (by omega)];omega
    intro z l u;rw [q _ (by omega) (by omega)];omega
  change Position a c k m j (j-1) R
  refine ⟨f,l,u,o,by omega,by omega,by omega,?_,fr.miss,fr.nextP,?_,?_,.inl fr,fr.parity s,?_⟩
  · intro z v;rw [q _ (by omega) (by omega)];omega
  · intro z p;unfold R puncture cut ground D at p;omega
  · intro z b e w;rw [q _ (by omega) (by omega)];omega
  rw [Gap.add R (j:=4*a+k+j+1) (by omega) (by omega),
      pop0 (by intro z l u;rw [q _ (by omega) (by omega)];omega),
      popfull (by intro z l u;rw [q _ (by omega) (by omega)];omega)]
  omega

theorem p2 (s : Bounds a c k m) (lift : Narrow.NoX a c k m) (b : Light a c k m) :
    P2 a c m := fun _j l u o=>loss s lift b (puncturePosition s l u o)
#print axioms loss
#print axioms p2

end
end Screen.DuoPass.Y.Jump

