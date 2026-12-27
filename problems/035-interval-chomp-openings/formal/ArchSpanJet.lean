import ArchSpanWingAll
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {l d L e z p : Nat}

theorem blockCount (g : i≤l) (r : b≤j)
    (p : ∀ y, i≤y → y<j → (P y ↔ l≤y ∧ y<b)) : pop P i j=b-l := by
  by_cases z:l≤b
  case neg =>rw [pop0 (fun y d q f=>by have :=(p y d q).mp f;omega)];omega
  rw [Rim.popAdd P g (by omega),Rim.popAdd P z r,
      pop0 (P:=P) (l:=i) (r:=l) (fun y d q f=>by have :=(p y d (by omega)).mp f;omega),
      pop0 (P:=P) (l:=b) (r:=j) (fun y d q f=>by have :=(p y (by omega) q).mp f;omega),
      popfull (fun y d q=>(p y (by omega) (by omega)).mpr ⟨d,q⟩)]
  omega

theorem cutCount (g : i≤l) (r : b≤j) (w : l≤x) (d : x<b)
    (p : ∀ y, i≤y → y<j → (P y ↔ l≤y ∧ y<b ∧ y≠x)) : pop P i j+1=b-l := by
  let Q : Pos:=fun y=> l≤y ∧ y<b
  have e:pop Q i j=b-l:=blockCount g r (fun _ _ _=>Iff.rfl)
  rw [←e]
  refine popDrop (by omega : i≤x) (by omega) ⟨w,d⟩ ?_
  intro y u v;rw [p y u v];unfold Q;omega

theorem wingFrom (s : Data a c k n) (h : Floor a c k P)
    (l : lo a k≤x) (d : x≤hi a) (v : ∀ i, lo a k≤i → i<lo a k+a → (P i ↔ i≠x))
    (e : lo a k≤z) (g : z≤x) (r : z%2=0) (t : z=hi a ↔ x=hi a)
    (w : ∀ i, lo a k≤i → i<hi a → (P (i+a) ↔ i<z))
    (b : ∀ i, hi a+a≤i → P i → z+a+k<i ∧ i<hi a+2*a ∧ (z=hi a → lo a k+2*a≤i))
    (q : narrowTop a k P) : Wing a c k n P := by
  have :=s.ranges
  refine ⟨h,?_,?_,q,?_,lo a k,z,Nat.le_refl _,e,by omega,by omega,r,?_,fun _=>rfl,?_,b⟩
  · have j:=cutCount (P:=P) (Nat.le_refl _) (Nat.le_refl _) l (by omega : x<hi a+1)
      (fun i u g=>by rw [v i u (by omega)];omega)
    rw [leftCount s];omega
  · unfold mid;rw [popfull (fun i u g=>(v _ (by omega) g).mpr (by omega))];omega
  · intro j l r;exact (v _ (by omega) (by omega)).mpr (by omega)
  · rw [v _ (by omega) (by omega)];omega
  intro i l r;rw [w i l r];omega

theorem turn (s : Data a c k n) (h : Room a c b P) (full : hi a+a≤b)
    (l : lo a k≤x) (d : x≤hi a) (o : x%2=1) : Answer a c P x (4*a) := by
  have :=s.ranges
  have p:P x:=h.haveAt _ (by omega) (by omega)
  have f:Floor a c k P:=⟨h.toReady,fun y t u=>h.haveAt _ t (by omega)⟩
  refine ⟨p,noise s (floorStep s f l) ?_⟩
  obtain ⟨e,u,q,r⟩:=takeV s.toSize l d p
  rw [ite_eq_right (by omega)] at r
  have t:P (hi a):=h.haveAt _ (by omega) (by omega)
  have v₀:v a k P%2=0:=by
    unfold Gate.v;rw [popfull (fun _ u l=>h.haveAt _ (by omega) (by omega))];omega
  have w₀:=bandCount (P:=cut a c P x) (Nat.le_refl _) l d (fun j b g=>by
    rw [q _ b (by omega),and_iff_right (h.haveAt _ (by omega) (by omega))];omega)
  exact ⟨u,.inr ⟨e.mpr ⟨t,by omega⟩,by omega,
    lo a k,⟨Nat.le_refl _,by omega,⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
      fun _ i t=>by omega⟩,by omega⟩⟩
#print axioms turn
end Span
end
end Current.Wide.Arch

