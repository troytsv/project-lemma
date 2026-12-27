import FanFifthALeft
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

namespace Window
structure Corner (a c k m : Nat) : Prop where
  tiny : ∀ {P},Room a c (3*a) P → (∀ t,t<a → (P (3*a+t) ↔ t≠5 ∧ t≠k+4)) →
    (∀ z,4*a≤z → (P z ↔ z=4*a+1)) → Loss a c off P
  big : ∀ {i P},6≤i → i≤m-2 → i%2=0 → Room a c (3*a) P →
    (∀ t,t<a → (P (3*a+t) ↔ t≠4 ∧ t≠k+i)) →
    (∀ z,4*a≤z → (P z ↔ z=4*a+1 ∨ 4*a+k+5≤z ∧ z<4*a+k+i)) → Loss a c off P
end Window

namespace Window
variable (s : Bounds a c k m) (h : Slab a c k m j P)
include s h

open FifthHigh.Dawn
theorem Slab.long (d:Corner a c k m) (l:4≤i) (v:i≤j) (e:i%2=0) :
    ¬goodAt a c off P (3*a+(k+i)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.u;have :=s.e
  let y:=if i=4 then 5 else 4
  have b:y=5 ∧ i=4 ∨ y=4 ∧ 6≤i := by unfold y;split <;> omega
  let T:=duo a c P (3*a+(k+i)) (3*a+y)
  have u : Room a c (3*a) P:=⟨h.f.toReady,fun z l u=>h.f.haveAt _ l (by omega)⟩
  have f:Room a c (3*a) T:=holdDuo s u (by omega) (by omega)
  have q(t)(v:t<a) : T (3*a+t) ↔ t≠y ∧ t≠k+i := by
    unfold T;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  have cap(z)(r:4*a≤z) : T z ↔ z=4*a+1 ∨ 4*a+k+5≤z ∧ z<4*a+k+i := by
    unfold T;rw [duo_eq]
    by_cases r':z=4*a+1
    · subst z;rw [and_iff_right ((h.small 1 (by omega)).mpr rfl)];unfold Gone D;omega
    by_cases z':z=4*a
    · subst z;have m : ¬P (4*a):=fun p=>by have :=(h.small 0 (by omega)).mp p;omega
      exact iff_of_false (fun p=>m p.1) (by omega)
    by_cases z':z≤4*a+4
    · exact iff_of_false (fun p=>h.miss z (by omega) z' p.1) (by omega)
    by_cases z':4*a+k+5≤z ∧ z<4*a+k+i
    · rw [h.ys _ (by omega) (by omega)];unfold Gone D;omega
    exact iff_of_false (fun p=>by have :=h.stop _ p.1;have :=p.2;unfold Gone D at this;omega) (by omega)
  apply Answer.reject (y:=3*a+y)
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  rcases b with ⟨b,w⟩|⟨b,w⟩
  · apply d.tiny f
    · intro t u;rw [q _ u];omega
    intro z r;rw [cap _ r];omega
  exact d.big (P:=T) (i:=i) w (by omega) e f (fun t u=>by rw [q _ u];omega) cap

theorem Slab.right (d:Corner a c k m) (l:1≤i) (u:i≤m) :
    ¬goodAt a c off P (3*a+(k+i)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.l
  by_cases e : headCount a k i P%2=1
  · exact (oddH s (evenTop s) h.toDesk l u e).reject
  have z:=Dawn.lane s h.toDesk (by omega : 2≤3) (by omega) (by omega : 3<k+i) (by omega)
  unfold headCount at e
  by_cases t:i%2=1 ∨ i=2
  · have eq : FifthHigh.ys a k (duo a c P (3*a+(k+i)) (3*a+3))%2=0 := by
      rw [cutH s l u]
      by_cases b:i≤3
      · rw [pop0 (by intros;omega)]
      rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),pop0 (by
        intro z l u p;have :=(h.ys z l (by omega)).mp p;omega)] at e
      omega
    exact (h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
      ((leaves s).odd z l u t eq)).reject
  apply h.long s d (by omega) _ (by omega)
  apply Nat.le_of_not_gt;intro b
  have :=Bay.twoHoles (P:=P) (by omega : 4*a+k+3≤4*a+k+3) (by omega : 4*a+k+3<4*a+k+j)
    (by omega : 4*a+k+j<4*a+k+i) (by intro z l u;rw [h.ys _ l (by omega)];omega)
  omega

theorem Slab.loss (d:Corner a c k m) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,w⟩
  by_cases b:x≤3*a
  · exact CoastPass.initial s.toSize s.e h.f (by omega) b ⟨p,w⟩
  by_cases r:x<4*a
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases v:i≤k
    · exact h.left s (by omega) v ⟨p,w⟩
    rw [show i=k+(i-k) by omega] at p w
    exact h.right s d (by omega) (by omega) ⟨p,w⟩
  by_cases u:x<4*a+3
  · have t :=(h.small (x-4*a) (by omega)).mp ((show x=4*a+(x-4*a) by omega) ▸ p)
    rw [show x=4*a+1 by omega] at p w
    exact h.edge s ⟨p,w⟩
  exact h.cover s _ (by omega) p ⟨p,w⟩
#print axioms Slab.loss
end Window
end Ends
end
end Screen.DuoPass.FanFifth
