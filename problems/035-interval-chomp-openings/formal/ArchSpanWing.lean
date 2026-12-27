import ArchSpanCycle
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

def narrowTop (a k : Nat) (P : Pos) := two P (hi a+a) (lo a k+2*a) (hi a+2*a)
structure Wing (a c k n : Nat) (P : Pos) : Prop extends Room a c (lo a k) P where
  lc : left a k P%2=0
  uc : mid a k P%2=0
  pair : narrowTop a k P
  clear : ∀ j, hi a+n≤j → j≤hi a+n+1 → P j
  band : ∃ t z, lo a k≤t ∧ t≤z ∧ z≤hi a ∧ t%2=0 ∧ z%2=0 ∧
    (P (hi a) ↔ z<hi a) ∧ (z=hi a → t=lo a k) ∧
    (∀ i, lo a k≤i → i<hi a → (P (i+a) ↔ t≤i ∧ i<z)) ∧
    (∀ x, hi a+a≤x → P x → z+a+k<x ∧ x<hi a+2*a ∧ (z=hi a → lo a k+2*a≤x))

theorem bandCount (p : lo a k≤t) (q : t≤z) (u : z≤hi a)
    (f : ∀ i, lo a k≤i → i<hi a → (P (i+a) ↔ t≤i ∧ i<z)) : w a k P=z-t := by
  unfold w
  rw [Rim.popAdd P (by omega : lo a k+a≤t+a) (by omega : t+a≤hi a+a),
    Rim.popAdd P (by omega : t+a≤z+a) (by omega : z+a≤hi a+a)]
  have r (x) (l : lo a k+a≤x) (d : x<hi a+a) : P x ↔ t+a≤x ∧ x<z+a := by
    have m:=f (x-a) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at m
    rw [m];omega
  rw [pop0 (P:=P) (l:=lo a k+a) (r:=t+a) (fun i l d b=>by have :=(r i l (by omega)).mp b;omega),
    pop0 (P:=P) (l:=z+a) (r:=hi a+a) (fun i l d b=>by have :=(r i (by omega) d).mp b;omega),
    popfull (fun i l d=>(r i (by omega) (by omega)).mpr ⟨l,d⟩)]
  omega

theorem Wing.bottom (h : Wing a c k n P) : base a k P := by
  obtain ⟨t,z,l,d,g,o,y,_,_,f,_⟩:=h.band
  exact .inl ⟨h.uc,h.lc,by rw [bandCount l d g f];omega⟩

theorem Wing.bound (_s : Data a c k n) (h : Wing a c k n P)
    (l : hi a+a≤x) (p : P x) : lo a k+a+k<x ∧ x<hi a+2*a := by
  obtain ⟨t,z,v,d,_,_,_,_,_,_,f⟩:=h.band
  have :=f _ l p;omega

theorem Wing.paired (s : Data a c k n) (h : Wing a c k n P) (l : hi a+a≤x) (p : P x)
    (ih : Again a c (Wing a c k n) P) : ¬goodAt a c off P x := by
  have :=s.ranges
  obtain ⟨y,u,_,q,b⟩:=Span.paired (a:=a) l (h.bound s l p).2 p (by omega) h.pair (by omega) (by omega) c
  apply retaliate q
  apply ih _ _ p
  obtain ⟨t,z,v,d,g,o,f,m,e,j,k₁⟩:=h.band
  refine ⟨shared2 s h.toRoom (by omega) (by omega),?_,?_,b,?_,t,z,v,d,g,o,f,?_,e,?_,?_⟩
  · rw [leftCount s,keep2 (by omega) (by omega),←leftCount s];exact h.lc
  · unfold mid;rw [keep2 (by omega) (by omega)];exact h.uc
  · intro i l d;exact (below2 (by omega) (by omega)).mpr (h.clear _ l d)
  · rw [below2 (by omega) (by omega)];exact m
  · intro i l q;rw [below2 (by omega) (by omega)];exact j i l q
  exact fun _ u p=>k₁ _ u p.1.1

theorem Wing.wash (s : Data a c k n) (h : Wing a c k n P) (l : lo a k≤x) (d : x<lo a k+a) :
    ∃ y, hi a<y ∧ y<lo a k+a ∧ cut a c P x y ∧ Bare a c k (duo a c P x y) := by
  have :=s.ranges
  obtain ⟨y,r,f,e⟩:∃ y, hi a+n≤y ∧ y≤hi a+n+1 ∧ x≠y := by
    by_cases g:x=hi a+n
    · exact ⟨hi a+n+1,by omega,by omega,by omega⟩
    exact ⟨hi a+n,by omega,by omega,g⟩
  refine ⟨_,by omega,by omega,⟨h.clear y r f,by unfold D;omega⟩,
    shared2 s h.toRoom l (by omega),?_⟩
  intro i p
  apply Nat.lt_of_not_ge;intro t
  have :=h.bound s t p.1.1
  exact p.2 (by unfold D;omega)
#print axioms Wing.paired
#print axioms Wing.wash
end Span
end
end Current.Wide.Arch

