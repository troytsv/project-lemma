import FanFifthGatePlay
import CoastPassUniversal
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
variable {F : Board}

structure MidBase (a c k m i : Nat) (F P : Board) : Prop where
  f : Room a c (3*a) P
  lo : 3≤i
  hi : i<m
  clear : ∀ z, z≤2 → ¬F z
  none : ∀ z, m≤z → z≤k → ¬F z
  par : pop F 2 (k+m-2)%2=1
  q : ∀ z, z<a → (P (3*a+z) ↔ (¬F z ∧ z<k+m-2) ∨ z=k+m-2 ∨ z=k+m-1 ∧ P (4*a))
  b : ∀ z, P (4*a+z) → z<i ∨ k+i<z ∧ z<k+m
  e : pop P (4*a+1) (4*a+i)%2=0

theorem MidBase.pivot (s : Bounds a c k m) (w : MidBase a c k m i F P)
    (l:i<j) (u:j<k+m-2) (v:P (3*a+j))
    (hit : ∀ z, k+i<z → z<k+m-2 → P (4*a+z) → j≤z ∧ z≤k+j) :
    Answer a c P (3*a+j) (3*a+(k+m-2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=w.lo;have :=w.hi
  let G : Board := fun z=>F z ∨ z=j
  let R := duo a c P (3*a+j) (3*a+(k+m-2))
  have hj : ¬F j:=by
    have h:=(w.q _ (by omega)).mp v
    exact (h.resolve_right (by omega)).1
  have h : R (4*a) ↔ P (4*a) :=
    ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have endx (y) (b:R y):y<4*a+i := by
    apply Nat.lt_of_not_ge;intro t
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤y)
    have :=w.b _ b.1.1
    have t₁:=b.1.2;have t₂:=b.2;unfold D at t₁ t₂
    have :=hit z (by omega) (by omega) b.1.1;omega
  refine ⟨v,⟨(w.q _ (by omega)).mpr (.inr (.inl rfl)),by unfold D;omega⟩,
    Gate.loss (F:=G) (P:=R) s ⟨kept s.toSize w.f (by omega) (by omega),?_,⟨j,?_⟩,?_,?_,
      fun z r=>by have:=endx _ r;omega,?_⟩⟩
  · intro z b q;have :=q.resolve_left (w.clear _ b);omega
  · intro z b t q;exact q.resolve_left (w.none _ (by omega) t)
  · have :=popDrop (P:=G) (Q:=F) (l:=2) (r:=k+m-2) (by omega:2≤j) u (Or.inr rfl)
      (by intro z d e;unfold G;by_cases v:z=j
          · subst z;simp [hj]
          simp [v])
    have :=w.par;omega
  · intro z d;rw [h];unfold R G duo cut D;rw [w.q _ d]
    by_cases f:F z <;> by_cases y:P (4*a) <;> simp [f,y] <;> omega
  rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),
    pop0 (l:=4*a+i) (by intro z d _ q;have:=endx z q;omega),Nat.add_zero,popEq (Q:=P)]
  · exact w.e
  intro z d e;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩

#print axioms MidBase.pivot
end
end Screen.DuoPass.FanFifth
