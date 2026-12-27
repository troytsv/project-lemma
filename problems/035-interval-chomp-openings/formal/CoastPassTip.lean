import CoastPassWedge
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


theorem shifted (s : Bounds a c k n) (w : DuoPass.Two a c n) (p : W (k+2))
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
  rw [eq];exact w.even _ pv cnt

theorem wedgeTwo (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n a P)
    (v : ∀ t, n≤t → t≤k+1 → ¬high a P t) (w : DuoPass.Two a c n)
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

#print axioms wedgeTwo
end
end Screen.Coast
