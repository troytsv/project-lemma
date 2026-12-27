import CoastPassSweep
import DuoPassRead
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


def none (a c k n : Nat) :=
  ∀ p : Prop, Loss a c off (back a c a (k+3) (fun t=>0<t ∧ band n p p t))

structure Wings (a c k n : Nat) : Prop where
  even : ∀ x, a-2≤x → x≤a → ∀ W, DuoPass.inside (k+2) x W →
    pop W (k+2) x%2=0 →
    Loss a c off (back a c x 1 (fun t=>(x≠a ∧ t=0) ∨ W t))
  odd : ∀ x, a-2≤x → x<a → ∀ W, DuoPass.inside (k+2) x W →
    pop W (k+2) x%2=1 →
    Loss a c off (back a c x a (fun t=>(0<t ∧ (t<n-2 ∨ t=n-1)) ∨ W t))

theorem wedgeEven (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n x P)
    (v : ∀ t, n≤t → t≤k+1 → ¬high a P t) (w : Wings a c k n)
    (e : pop (remnant a k x P) (k+2) x%2=0) : Answer a c P (4*a+x) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b : x=a ∨ x=a-2 ∨ x=a-1 :=g.elim (fun u=>.inl u.1) (fun u=>.inr u.1)
  refine frontA s h (by omega) (by omega) (by omega) (by omega)
    ?_ (w.even x (by omega) (by omega) _ (fun _ m=>⟨m.1,m.2.1⟩) e)
  intro t
  rw [←and_assoc,remains s h g v]
  unfold kept rest band
  constructor
  · rintro ⟨(⟨d,u|⟨u,_⟩|⟨u,_⟩⟩|p),l⟩
    · exact .inl (by omega)
    · omega
    · omega
    exact .inr p
  rintro (⟨l,d⟩|p)
  · exact ⟨.inl ⟨.inl l,.inl (by omega)⟩,by omega⟩
  exact ⟨.inr p,by have :=p.1;have :=p.2.1;omega⟩

theorem wedgeOdd (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n x P)
    (v : ∀ t, n≤t → t≤k+1 → ¬high a P t) (w : Wings a c k n)
    (d : x≠a) (e : pop (remnant a k x P) (k+2) x%2=1) :
    Answer a c P (4*a+x) (4*a+a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨b,p,q⟩:=g.resolve_left (fun t=>d t.1)
  refine frontA s h (by omega) (by omega) (by omega) (by omega)
    ?_ (w.odd x (by omega) (by omega) _ (fun _ m=>⟨m.1,m.2.1⟩) e)
  intro t
  rw [←and_assoc,remains s h g v]
  unfold kept rest band
  simp only [p,q,and_false,false_or,and_true]
  constructor
  · rintro ⟨(⟨_,u⟩|m),l⟩
    · exact .inl (by omega)
    exact .inr m
  rintro (⟨l,r⟩|m)
  · exact ⟨.inl ⟨.inl d,r⟩,by omega⟩
  exact ⟨.inr m,by have :=m.1;have :=m.2.1;omega⟩

theorem wedgeNone (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n a P)
    (v : ∀ t, n≤t → t≤k+1 → ¬high a P t) (w : none a c k n)
    (d : ¬remnant a k a P (k+2)) :
    Answer a c P (4*a+a) (4*a+(k+3)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b := (g.resolve_right (by rintro ⟨r,_⟩;omega)).2
  refine frontA s h (by omega) (by omega) (by omega) (by omega)
    ?_ (w (high a P (n-1)))
  intro t
  rw [←and_assoc,remains s h g v]
  unfold rest kept
  rw [b]
  constructor
  · rintro ⟨(⟨z,y⟩|m),l⟩
    · exact ⟨by omega,y⟩
    have :=m.1;have :=m.2.1
    exact False.elim (d (by rwa [show k+2=t by omega]))
  rintro ⟨l,r⟩
  have t' : t<n := by rcases r with u|⟨u,_⟩|⟨u,_⟩ <;> omega
  exact ⟨.inl ⟨.inr (by omega),r⟩,by omega⟩

#print axioms wedgeEven
#print axioms wedgeOdd
#print axioms wedgeNone
end
end Screen.Coast
