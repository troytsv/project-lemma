import CoastPassComplete
import DuoPassRig
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {W : Board}
namespace Parity

def EvenReturns (a c n:Nat) :=
  ∀ W, DuoPass.inside (6*a+2-n) (6*a) W → pop W (6*a+2-n) (6*a)%2=0 →
    Loss a c off (DuoPass.board a c 2 2 1 2 W DuoPass.nil)

theorem shifted (s : Bounds a c k n) (w : EvenReturns a c n) (p : W (k+2))
    (v : DuoPass.inside (k+2) a W) (e : pop W (k+2) a%2=1) :
    Loss a c off (back a c a 2 (fun t=>t=1 ∨ W t ∧ t≠k+2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let T : Board := fun t=>W t ∧ t≠k+2
  let V : Board := fun t=>5*a≤t ∧ T (t-5*a)
  have pv : DuoPass.inside (6*a+2-n) (6*a) V := by
    rintro y ⟨l,r,d⟩;have :=v _ r;omega
  have cnt : pop V (6*a+2-n) (6*a)%2=0 := by
    have z:=popDrop (Q:=T) (l:=k+2) (r:=a) (by omega) (by omega) p
      (fun _ _ _=>Iff.rfl)
    rw [show 6*a+2-n=5*a+(k+3) by omega,show 6*a=5*a+a by omega,
      DuoPass.popShift (W:=V) (Q:=T) (5*a) (k+3) a (by intro j _ _;unfold V;simp)]
    rw [Rim.popAdd T (by omega : k+2≤k+3) (by omega : k+3≤a)] at z
    have y : pop T (k+2) (k+3)=0 := pop0 (by rintro i b u ⟨_,_⟩;omega)
    omega
  have eq : back a c a 2 (fun t=>t=1 ∨ W t ∧ t≠k+2)=
      DuoPass.board a c 2 2 1 2 V DuoPass.nil := by
    funext y;apply propext
    unfold back DuoPass.board V T DuoPass.nil
    constructor
    · rintro (⟨l,b,_,d⟩|⟨r,j|m⟩)
      · exact .inl ⟨l,b,d,d⟩
      · exact .inr (.inl (by omega))
      exact .inr (.inr (.inl ⟨r,m⟩))
    rintro (⟨l,b,d,_⟩|z|⟨r,j⟩|m)
    · exact .inl ⟨l,b,by omega,d⟩
    · exact .inr ⟨by omega,.inl (by omega)⟩
    · exact .inr ⟨r,.inr j⟩
    contradiction
  rw [eq];exact w _ pv cnt

theorem wedgeTwo (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n a P)
    (v : ∀ t, n≤t → t≤k+1 → ¬high a P t) (w : EvenReturns a c n)
    (d : remnant a k a P (k+2)) (e : pop (remnant a k a P) (k+2) a%2=1) :
    Answer a c P (4*a+a) (4*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine frontA s h (by omega) (by omega) (by omega) (by omega)
    ?_ (shifted s w d (fun _ m=>⟨m.1,m.2.1⟩) e)
  intro t
  rw [←and_assoc,remains s h g v]
  unfold rest band kept
  constructor
  · rintro ⟨(⟨b,r|⟨r,_⟩|⟨r,_⟩⟩|m),l⟩
    · exact .inl (by omega)
    · omega
    · omega
    exact .inr ⟨m,by omega⟩
  rintro (r|⟨m,t'⟩)
  · exact ⟨.inl ⟨.inr (by omega),.inl (by omega)⟩,by omega⟩
  exact ⟨.inr m,by have :=m.1;have :=m.2.1;omega⟩

theorem excludeEdge (s : Bounds a c k n) (h : earlier a c n P)
    (g : Returns a c k n) (w : EvenReturns a c n)
    (l : k<x) (u : x≤a) : ¬goodAt a c off P (4*a+x) := by
  intro p
  have b:=select s h g.simple l u p
  have v:=empty s h b g.first p
  by_cases e : pop (remnant a k x P) (k+2) x%2=0
  · exact (wedgeEven s h b v g.wings e).reject p
  by_cases d : x=a
  · subst x
    by_cases z : remnant a k a P (k+2)
    · exact (wedgeTwo s h b v w z (by omega)).reject p
    exact (wedgeNone s h b v g.nil z).reject p
  exact (wedgeOdd s h b v g.wings d (by omega)).reject p

theorem locked (s : Bounds a c k n) (h : earlier a c n P)
    (g : Returns a c k n) (w : EvenReturns a c n)
    (a₀ : ∀ {P}, Room a c (3*a) P →
      (∀ t, t<a → (P (3*a+t) ↔ t≠n+1)) → (∀ t, P (4*a+t) ↔ 1≤t ∧ t≤n) → Loss a c off P)
    (d : x<base a n) (p : goodAt a c off P x) : ∃ i, slot n i ∧ x=4*a+i := by
  by_cases y : x<4*a
  · exact False.elim (excludeQ s h g.gaps y p)
  by_cases z : x=4*a
  · subst x; exact False.elim ((capA s h a₀).reject p)
  by_cases b : 5*a<x
  · exact False.elim (excludeB s h g.gaps b d p)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
  by_cases t : i≤k
  · exact ⟨i,ridge s h g.simple (by omega) t p,rfl⟩
  exact False.elim (excludeEdge s h g w (by omega) (by omega) p)

end Parity

theorem restriction (s:Params a c r n) (l:10≤n) (w:3*n≤r) (h:earlier a c n P)
    (d:x<base a n) (p:goodAt a c off P x) : ∃ i,slot n i ∧ x=4*a+i :=
  let b:=bounds s l w
  Parity.locked b h (returns b) (fun _ v e=>(DuoPass.fifthBound s l w).lift s l v e)
    (fun f=>CrestPass.shortA b.toSize b.e l b.w f) d p

theorem below (s:Params a c r n) (l:10≤n) (w:3*n≤r) : Screen.below a c n :=
  fun _ h _ d _ p=>restriction s l w h d p

theorem tests (s:Params a c r n) (l:10≤n) (w:3*n≤r) (h:DuoPass.Rig a c n) :
    Tests a c r n :=
  ⟨below s l w, (DuoPass.rig s l w h).1, (DuoPass.rig s l w h).2⟩

#print axioms restriction
#print axioms below
#print axioms tests
end
end Screen.Coast
