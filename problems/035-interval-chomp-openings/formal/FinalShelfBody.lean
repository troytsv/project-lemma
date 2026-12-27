import FinalShelfBorder
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


structure Strip (a c k m : Nat) (P : Board) : Prop where
  f : Ready a c P
  cap : ∀ z, P z → z<4*a
  row : ∀ z, 2*a≤z → z<3*a → (P z ↔ z≠3*a-1)
  q : P (3*a)
  top : ¬P (3*a+k+m)
  pen : ¬P (3*a+k+(m-1))

def state (b : Bool) : Slot := if b then lit else Profile.both

theorem Strip.tip (s : Bounds a c k m) (u : Strip a c k m P) :
    Profile.tip a P=Profile.right := by
  have :=s.sum;have :=s.offset;have :=s.l
  simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
  exact ⟨(u.row _ (by omega) (by omega)).mpr (by omega),u.q,by intro p;have :=u.cap _ p;omega⟩

theorem Strip.edge (s : Bounds a c k m) (u : Strip a c k m P) (b : Bool)
    (mid : ∀ i, m<i → i≤k → (P (3*a+i) ↔ b=false ∨ i≠m+1)) :
    Edge a k m P Profile.both Profile.both (state b) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  intro i l r
  have d := (u.row (2*a+i) (by omega) (by omega)).mpr (by omega)
  by_cases e : i=m+1
  · rw [ite_eq_right (by omega),ite_eq_left e]
    cases b with
    | true => exact slotLit.mpr ⟨by rw [mid i l r];simp [e],d⟩
    | false => exact slotBoth.mpr ⟨(mid i l r).mpr (.inl rfl),d⟩
  simp only [ite_eq_right e,ite_self]
  exact slotBoth.mpr ⟨(mid i l r).mpr (.inr e),d⟩

theorem Strip.law (s : Bounds a c k m) (u : Strip a c k m P)
    (b : Bool) (mid : ∀ i, m<i → i≤k → (P (3*a+i) ↔ b=false ∨ i≠m+1))
    (w : Bright a j P) (l : j≤m) (p : (lo a P m+hi a k P m)%2=b.toNat) : Loss a c off P := by
  have :=s.l;have :=s.w;have :=s.offset;have :=s.sum;have :=s.e
  obtain ⟨n,r⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  apply (transfer s u.f u.cap (u.tip s) (u.edge s b mid)
    (s':=12) (d:=if b then 16 else 7) (by decide +kernel) (by decide +kernel)
    (by cases b <;> decide +kernel) r).mpr
  have g (i) (l : 1≤i) (r : i<m) := (u.row (2*a+k+i) (by omega) (by omega)).mpr (by omega)
  have h (i) (l : 1≤i) (r : i≤m) := (u.row (2*a+i) (by omega) (by omega)).mpr (by omega)
  refine soloTrace n b w (by omega)
    (lostAt (h _ (by omega) (by omega)) ?_ ?_)
    (crownAt (h _ (by omega) (by omega)) (g _ (by omega) (by omega)) ?_)
    (fun i l d => glyphAt (h _ l (by omega)) (g _ l (by omega))) (by rw [r];exact p)
  · rw [u.row _ (by omega) (by omega)];omega
  · rw [r];exact u.top
  rw [show 3+2*n+2=m-1 by omega];exact u.pen

structure Base (a c k m j : Nat) (P : Board) : Prop extends Strip a c k m P where
  mid : ∀ i, m<i → i≤k → P (3*a+i)
  lead : Bright a j P
  bound : j≤m
  parity : (lo a P m+hi a k P m)%2=0

theorem Base.bare (s : Bounds a c k m) (u : Base a c k m j P) : Loss a c off P :=
  u.law s false (fun _ l r => iff_of_true (u.mid _ l r) (.inl rfl)) u.lead u.bound u.parity

#print axioms Base.bare

end UpperShelf
end
end Screen.DuoPass.FifthHigh
