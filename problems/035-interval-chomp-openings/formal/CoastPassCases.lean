import CoastPassDock
namespace Screen.Coast.Wing
open Interval Layers Current.Wide.Arch
open Screen.DuoPass
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


def lowReply (a q u z : Nat) :=
  if z≤4*a then 3*a+q
  else if z=4*a+u then 4*a+2
  else 4*a+u

def highReply (a k n x u z : Nat) :=
  if z<4*a then 3*a+(n-1)
  else if z=4*a then (if x=a-2 then 3*a+(n+1) else 3*a+(n-1))
  else if 5*a≤z then 3*a+(n-2)
  else if z=other a x then 4*a+n
  else if 4*a+3≤z ∧ z<4*a+(n-2) ∧ z%2=1 then
    (if x=a-2 then 3*a+(n-1) else k+z)
  else if z=4*a+u then 4*a+1
  else 4*a+u

structure Fixed (a c n : Nat) (P : Board) (skip : Nat) (f : Nat → Nat) : Prop where
  lower : ∀ z, 3*a<z → z≤3*a+n → ¬Loss a c off (cut a c P z)
  turns : ∀ z, 4*a-n≤z → P z → z≠skip → Loss a c off (duo a c P z (f z))

def Legal (a c k n : Nat) (P : Board) (skip u : Nat) (f : Nat → Nat) :=
  ∀ z, 4*a-n≤z → P z → z≠skip → cut a c P z (f z) ∧
    ∀ b, 5*a+(k+2)≤b → b<u → D a c z b ∨ D a c (f z) b

theorem turns (s : Bounds a c k n) {skip u : Nat} {f : Nat → Nat}
    (d : Dock a c k P) (g : Fixed a c n P skip f) (r : Legal a c k n P skip u f)
    (w : inside (5*a+(k+2)) u W) (z : Nat) (p : P z) (v : z≠skip) :
    ¬Loss a c off (cut a c (augment P W) z) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases b : z≤3*a+n
  · have eq : cut a c (augment P W) z=cut a c P z := by
      funext j;apply propext
      refine ⟨?_,fun y=>⟨.inl y.1,y.2⟩⟩
      rintro ⟨p|p,f⟩
      · exact ⟨p,f⟩
      have :=w _ p;unfold D at f;omega
    rw [eq]
    by_cases q : z≤3*a
    · exact fun t=>CoastPass.initial s.toSize s.e d.floor (by omega) q ⟨p,t⟩
    exact g.lower z (by omega) b
  by_cases t : z<4*a-n
  · have y:=CoastPass.center s.toSize s.e d.floor (by omega) (j:=z-3*a) (by omega) (by omega)
    rw [show 3*a+(z-3*a)=z by omega] at y
    exact clearing w (by intro i a b;unfold D;omega) y.2.1 y.2.2
  have h:=r z (by omega) p v
  exact clearing w h.2 h.1 (g.turns z (by omega) p v)

theorem standard (s : Bounds a c k n) {u : Nat} {f : Nat → Nat}
    (d : Dock a c k P) (g : Fixed a c n P 0 f) (r : Legal a c k n P 0 u f)
    (b : u≤6*a) (w : inside (5*a+(k+2)) u W) (e : pop W (5*a+(k+2)) u%2=0) :
    Loss a c off (augment P W) := by
  refine carry d.cap (by omega) w e ?_ (by omega)
  intro V v _ z p
  exact turns s d g r v z p (by have :=(d.floor.ok.1 z p).1;omega)

#print axioms standard
end
end Screen.Coast.Wing
