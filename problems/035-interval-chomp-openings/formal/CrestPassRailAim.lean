import CrestPassDark
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast


def EvenY (a c k m : Nat) : Prop :=
  ∀ P, Room a c (3*a) P → P (3*a) → P (3*a+1) →
    (∀ j, m<j → j≤k → P (3*a+j)) → hs a P%2=0 →
    (∀ x, P x → 4*a<x → 4*a+k<x ∧ x<5*a) → ys a k P%2=0 →
    (∃ j, 2≤j ∧ j≤m ∧ ¬P (3*a+j)) → Loss a c off P

def Mid (a k m : Nat) (P : Board) := ∀ j, m<j → j≤k → P (3*a+j)

theorem Rail.mid (s : Bounds a c k m) (h : Rail a c k P)
    (p : ys a k P%2=1) : Mid a k m P := by
  unfold ys at p
  obtain ⟨x,l,u,r⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
  exact fun j g b=>h.middle s r (by omega) u g b

theorem Rail.aim (s : Bounds a c k m) (g : EvenY a c k m) (h : Rail a c k P)
    (d : hs a P%2=1) (p : ys a k P%2=1) (q : ¬P (3*a+2)) (l : 2≤i) (u : i<a)
    (v : P (3*a+i)) (r : ys a k (cut a c P (3*a+i))%2=0) :
    Answer a c P (3*a+i) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=cut a c P (3*a+i)
  let T:=cut a c R (4*a+1)
  have b : Rail a c k R:=h.trim s (by omega) (by omega) (.inl (by omega))
  have f : Room a c (3*a) T:=kept s.toSize h.f (by omega) (by omega)
  have a₀ : T (3*a) := ⟨b.q0,by unfold D;omega⟩
  have a₁ : T (3*a+1) := ⟨b.q1,by unfold D;omega⟩
  have cap (x) (p : T x) (l : 4*a<x) : 4*a+k<x ∧ x<5*a := by
    have := b.top _ p.1 (by omega);have z:=p.2;unfold D at z;omega
  have z : hs a T%2=0 := by
    unfold T R;rw [extra (by omega),h.holes s (by omega) u v];omega
  have m' : ∀ j, m<j → j≤k → j≠i → T (3*a+j) := by
    intro j a' b' e
    exact ⟨⟨h.mid s p _ a' b',by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨v,b.tip,?_⟩
  change Loss a c off T
  by_cases t : m<i ∧ i≤k
  · refine Narrow.bare s f a₀ ?_ (.inl a₁) z ?_
    · intro x q;apply Nat.le_of_not_gt;intro l
      have :=cap _ q l;exact q.1.2 (by unfold D;omega)
    rw [popSingle (x:=i) (by omega) (by omega) (fun p=>p.1.2 (.inl rfl))
      (by intro j d e p;exact Classical.byContradiction fun n=>p (m' _ (by omega) (by omega) n))]
    omega
  refine g _ f a₀ a₁ (fun j l r=>m' _ l r (by omega)) z cap ?_
    ⟨2,by omega,by omega,fun r=>q r.1.1⟩
  have eq : ys a k T=ys a k R := by
    apply popEq;intro j l r;exact and_iff_left (by unfold D;omega)
  rw [eq];exact r

theorem Rail.after (s : Bounds a c k m) (h : Rail a c k P)
    (d : hs a P%2=1) (p : ys a k P%2=1)
    (q : ¬P (3*a+2)) (l : 4*a+k<x) (v : P x) :
    Shelf a c k m (duo a c P (3*a+1) x) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have u : x<5*a := by have :=h.top _ v (by omega);omega
  refine ⟨kept s.toSize h.f (by omega) (by omega),
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩,fun r=>r.1.2 (.inl rfl),
    fun r=>q r.1.1,fun j l u=>⟨⟨h.mid s p _ l u,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_,?_⟩
  · intro y t e;have :=h.top _ t.1.1 e;have z:=t.1.2;unfold D at z;omega
  · unfold duo;rw [extra (by omega),h.holes s (by omega) (by omega) h.q1];omega
  have f : ¬P (4*a+k+1) := fun p=>q (h.link s p (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega))
  have t:=popDrop (Q:=duo a c P (3*a+1) x) (by omega : 4*a+k+1≤x) u v (by
    intro i l r;rw [duo_eq];apply and_congr_right;intro p
    have : i≠4*a+k+1 := fun r=>f (r ▸ p)
    unfold Gone D;omega)
  unfold ys at p ⊢;omega

#print axioms Rail.aim
#print axioms Rail.after

end
end Screen.DuoPass.FifthHigh
