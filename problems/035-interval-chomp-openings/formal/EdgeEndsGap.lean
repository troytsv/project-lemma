import EdgeEndsTop
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

variable {j : Nat}

def Gap (a c t j : Nat) (P : Board) :=
  ∀ y, a+2≤y → y<a+c+1 → (P y ↔ t≤y ∧ y≠j)

theorem Gap.mn (v : Gap a c t j P) (l : a+3≤t) (r : t<j) (k : j<a+c+1) :
    MinZ a c t P := by
  refine ⟨l,by omega,(v t (by omega) (by omega)).mpr (by omega),?_⟩
  intro y i q p; have := (v y i (by omega)).mp p; omega

theorem Gap.size (v : Gap a c t j P) (l : a+3≤t) (r : t<j) (k : j<a+c+1) :
    Z a c P+1=a+c+1-t := by
  have e : pop P t (a+c+1)+1=pop (fun _ => True) t (a+c+1) := by
    apply popDrop (by omega : t≤j) k trivial
    intro y i q; rw [v y (by omega) q]; simp [i]
  rw [popfull (P:=fun _ => True) (by intros; trivial)] at e
  unfold Z; rw [popAdd _ (show a+2≤t by omega) (by omega),
    pop0 (l:=a+2) (by intro y i q p; have := (v y i (by omega)).mp p; omega),Nat.zero_add]; exact e

theorem makeShelf (s : Size a c) (u : Shut a c P) (f : Floor a c P)
    (al : AllLow a c P) (b : Below a c (2*a+2) P)
    (h : edge a P=0 ∨ edge a P=2) (g : Gap a c t j P) (l : a+3≤t)
    (r : t<j) (k : j<a+c+1) (e : t%2=0)
    (w : pop P (a+c+2) (2*a+2)%2=1) : Shelf a c t P := by
  have := s.odd; have := s.even
  have z := g.size l r k
  exact ⟨rack s u f al b,al,h,by omega,w,g.mn l r k,e,by omega⟩

structure Narrow (a c t j : Nat) (P : Board) : Prop extends Shelf a c t P where
  side : edge a P=0
  b : Below a c (2*a) P
  gap : Gap a c t j P
  j1 : t<j
  j2 : j<a+c+1
  allE : j≠a+c-1 → ∀ y, a+c+2≤y → y<2*a → P y

theorem Narrow.special (s : Size a c) (w : Strips a c) (v : Narrow a c t j P)
    (eq : j=t+2) (le : j<a+c-1) : Good a c (duo a c P t (j-a+1)) := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  have l := v.mn.1; have r := v.j2; have e := v.evenT
  have p := v.mn.2.2.1; have q := v.al (j-a+1) (by omega)
  have d : ¬D a c t (j-a+1) := by unfold D; omega
  have nn := cntN s p q d; have oo := cntO s p q d
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at nn
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at oo
  have nn' := v.n; have oo' := v.o; have op := v.al.nonzero s
  have hh := (sameHeads (P:=P) (x:=t) (y:=j-a+1) s (by omega) (by omega) (by omega) (by omega)).1
  have h := v.side
  have z : ∀ y, a+2≤y → y<a+c+1 → (duo a c P t (j-a+1) y ↔ y=t+1) := by
    intro y i k; rw [duo_eq,v.gap y i k]; unfold Gone D; omega
  have t' := (z (t+1) (by omega) (by omega)).mpr rfl
  have low : ∀ y, a+c+2≤y → duo a c P t (j-a+1) y → t+1+a+1≤y+c := by
    intro y i p; have d := p.2; unfold D at d; omega
  apply singleGood s w
  refine ⟨floorD s v.toFloor (by omega) (by omega) (by omega) (by omega),(v.shut.after s _).after s _,
    ((v.b.after t).after _).enlarge (by omega),
    ⟨by omega,by omega,t',fun y i k b => by have := (z y i (by omega)).mp b; omega⟩,
    by omega,by omega,popSingle (by omega) (by omega) t' (fun y i k => (z y i k).mp),
    by omega,by omega,by omega,by omega,(duo_eq ..).mpr ⟨v.al c (by omega),by unfold Gone D; omega⟩,
    ?_,low⟩
  have lo : ∀ y, a+c+2≤y → y<2*a → (duo a c P t (j-a+1) y ↔ j+a+2-c≤y) := by
    intro y i k; rw [duo_eq,and_iff_right (v.allE (by omega) y i k)]; unfold Gone D; omega
  rw [popAdd _ (show a+c+2≤2*a by omega) (by omega),
    pop0 (l:=2*a) (by intro y i _ p; have h := v.b _ p.1.1; unfold plain at h; omega),Nat.add_zero,
    popAdd _ (show a+c+2≤j+a+2-c by omega) (by omega),
    pop0 (l:=a+c+2) (by intro y i k p; have := (lo y i (by omega)).mp p; omega),Nat.zero_add,
    popfull (by intro y i k; exact (lo y (by omega) k).mpr i)]
  omega

#print axioms Narrow.special
end
end EdgeEnds
