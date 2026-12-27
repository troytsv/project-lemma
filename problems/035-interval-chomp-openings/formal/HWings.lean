import HSplit
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem reply (g : Frame a c r d) (s : Wings a c r d P) (m : ¬triple a P)
    (z : ¬criterion a r P) : gives a c r P := by
  have n : ¬even a r P := fun h => z (.inl h)
  unfold even at n
  by_cases e : low a r P%2=1 ∧ high a r P%2=1
  · exact two g s m e.1 e.2 (fun h => z (.inr h))
  by_cases v : bot a P%2=1
  · exact oddBot g s m (by omega) v
  exact evenBot g m (by omega) (by omega)

theorem wings (g : Frame a c r d) (s : Wings a c r d P) :
    Loss a c (triple a) P ↔ ¬triple a P ∧ criterion a r P := by
  induction d0 : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have step (x) (p : P x) : Loss a c (triple a) (cut a c P x) ↔
        ¬triple a (cut a c P x) ∧ criterion a r (cut a c P x) :=
      ih _ (d0 ▸ dropSize a c p _ (s.size x p)) (s.keep x) rfl
    rw [recursion]
    apply and_congr_right
    intro m
    constructor
    · intro w
      apply Classical.byContradiction; intro n
      obtain ⟨x,p,b,k⟩ := reply g s m n
      exact w ⟨x,p,(step x p).mpr ⟨b,k⟩⟩
    rintro w ⟨x,p,q⟩
    obtain ⟨m,e⟩ := (step x p).mp q
    exact blocked g s p w m e

theorem wingsOdd (g : Frame a c r d) (s : Wings a c r d P) (m : ¬triple a P)
    (u : low a r P%2=1) (v : high a r P%2=1) (l : first a r P b) (h : topEnd a r P j) :
    Loss a c (triple a) P ↔ (bot a P+b+j+r)%2=0 := by
  rw [wings g s,and_iff_right m]
  constructor
  · rintro (e|⟨_,_,b',j',lb,hj,z⟩)
    · unfold even at e; omega
    have := l.le lb.2.1
    have := lb.le l.2.1
    have : j'≤j := Nat.le_of_not_gt fun o => h.2.2.2 _ o hj.2.1 hj.2.2.1
    have : j≤j' := Nat.le_of_not_gt fun o => hj.2.2.2 _ o h.2.1 h.2.2.1
    omega
  intro p; exact .inr ⟨u,v,b,j,l,h,p⟩

#print axioms wings

end
end EvenH
