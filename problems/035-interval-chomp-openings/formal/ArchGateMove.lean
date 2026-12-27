import ArchGateStay
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem approach (s : Size a c k n) (o : n%2=1)
    (h : Frame a c k n P) (b : ¬key a k P) (e : ¬even a k P) :
    moveTo a c k P (key a k) := by
  have f:lo a k≤hi a:=by have :=s.sum;have :=s.offset;have :=s.big;unfold lo hi;omega
  by_cases p:P (hi a)
  case neg=>exact missing s h.toReady b e p
  unfold even at e
  by_cases t:w a k P%2=1
  case neg =>
    obtain ⟨u,q,_,r⟩:=takeV s f (Nat.le_refl _) p
    rw [ite_eq_left rfl] at r
    have :=topV (k:=k) s p
    exact ⟨_,f,p,q,.inl ⟨fun y=>(u.mp y).2 rfl,by omega,by omega⟩⟩
  obtain ⟨i,g⟩:=pickW t
  by_cases z:v a k P%2=i%2
  · exact g.repair s h.toReady p z
  have y:P (hi a+a):=Classical.byContradiction (fun u=>b ⟨u,.inr ⟨p,t,i,g,z⟩⟩)
  obtain ⟨k₁,k₂,k₃,k₄⟩:=takeW s f (Nat.le_refl _) y
  rw [ite_eq_left rfl] at k₄
  exact ⟨_,by omega,y,fun t=>(k₂.mp t).2 rfl,
    .inr ⟨k₁.mpr p,by omega,i,g.afterTop s,by omega⟩⟩

theorem decideLayer {F J : Pos → Prop}
    (inside : ∀ Q, F Q → ∀ x, lo a k≤x → F (cut a c Q x))
    (bounded : ∀ Q, F Q → ∀ x, Q x → x<6*a)
    (safe : ∀ Q, F Q → J Q → (∀ x, x<lo a k → ¬goodAt a c off Q x) ∧ ¬moveTo a c k Q J)
    (reach : ∀ Q, F Q → ¬J Q → (∃ x, x<lo a k ∧ goodAt a c off Q x) ∨ moveTo a c k Q J)
    (q : F P) : Loss a c off P ↔ J P := by
  induction z : count P (6*a) using Nat.strongRecOn generalizing P with
  | ind b ih =>
    have step (x) (l:lo a k≤x) (d:P x) : Loss a c off (cut a c P x) ↔ J (cut a c P x) := by
      have dec : count (cut a c P x) (6*a)<count P (6*a) :=
        size_down (fun _ u=>u.1) d (fun t=>t.2 (.inl rfl)) _ (bounded _ q x d)
      exact ih _ (z ▸ dec) (inside _ q x l) rfl
    rw [Interval.recursion]
    constructor
    · intro r;apply Classical.byContradiction;intro ne
      rcases reach _ q ne with ⟨x,_,t⟩|⟨x,l,p,t⟩
      · exact r.2 ⟨x,t⟩
      exact r.2 ⟨_,p,(step x l p).mpr t⟩
    intro t
    obtain ⟨g,d⟩:=safe _ q t
    refine ⟨id,?_⟩
    rintro ⟨x,l⟩
    by_cases e:x<lo a k
    · exact g x e l
    exact d ⟨x,by omega,l.1,(step x (by omega) l.1).mp l.2⟩

theorem ridgeLaw (s : Size a c k n) (o : n%2=1) (u : 2*n≤k+1) (h : Ridge a c k n P) :
    Loss a c off P ↔ even a k P :=
  decideLayer (F:=Ridge a c k n) (k:=k)
    (fun _ z _ l=>z.top s l) (by intro Q z x p;have :=z.region s p;omega)
    (by intro Q z t;exact ⟨fun _ e=>ridgeEarly s o u z (by unfold lo at e;omega),ridgeAvoid s z t⟩)
    (fun _ q e=>.inr (ridgeReturn s q e)) h
#print axioms ridgeLaw
#print axioms approach
end Gate
end
end Current.Wide.Arch

