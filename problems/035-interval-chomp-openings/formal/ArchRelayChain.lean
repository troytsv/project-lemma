import ArchRelayParity
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem relayPrefix (s : Size a c k n) (h : Ready a c P)
    (g : n+2*r≤k) (p : stamp a k P (n+2*r+1) t ∈ v0) :
    ∃ z, outside n (slot a P) r t=beginAt z ∧ stamp a k P (n+1) z ∈ v0 := by
  induction r generalizing t with
  | zero => exact ⟨t,rfl,p⟩
  | succ r ih =>
    rw [show n+2*(r+1)+1=n+(0+2*r+2)+1 by omega] at p
    have u:=descend e1 s h (by omega) p
    have w:=descend e2 s h (i:=n+(0+2*r+1)) (by omega) u
    rw [outside]
    apply ih (by omega)
    rw [show n+2*r+1=n+(0+2*r+1) by omega]
    exact w

def good (a : Nat) (P : Pos) := ink P (2*a)

theorem finish (s : Size a c k n) (o : n%2=1) (h : Base a c k n P)
    (p : stamp a k P 4 t ∈ v5 (good a P)) :
    doneAt (joint a k P 3) (joint a k P 2) (joint a k P 1) (tip a P) t=1 := by
  have :=s.big;have :=s.wide;have :=s.offset;have :=s.sum
  have u:=descend (e9 _) s h.toReady (i:=3) (by omega) p
  have w:=descend (e10 _) s h.toReady (i:=2) (by omega) u
  let z:=t10 (t9 t (slot a P 3)) (slot a P 2)
  have e:=exit _ _ w _ _ (joinQ s h z)
  have b:=offB.mpr (show ¬P (3*a+k+1) by intro x;have :=h.bound _ x;omega)
  have c₁:=offB.mpr (show ¬P (4*a) by intro x;have :=h.bound _ x;omega)
  rw [jointRead s h (by decide) (by omega),jointRead s h (by decide) (by omega)]
  unfold joint tip
  rw [b,c₁,onB.mpr h.one,joinD s o h z]
  exact e

theorem walk (s : Size a c k n) (o : n%2=1) (h : Base a c k n P)
    (g : 3+2*m<n) (p : stamp a k P (3+2*m+1) t ∈ v5 (good a P)) :
    inside (joint a k P) (tip a P) m t=1 := by
  induction m generalizing t with
  | zero => exact finish s o h p
  | succ m ih =>
    have :=s.wide
    rw [show 3+2*(m+1)+1=3+2*m+2+1 by omega] at p
    have u:=descend (e7 _) s h.toReady (by omega) p
    have w:=descend (e8 _) s h.toReady (i:=3+2*m+1) (by omega) u
    rw [inside,jointRead s h (i:=3+2*m+2) (by omega) (by omega),
        jointRead s h (i:=3+2*m+1) (by omega) (by omega)]
    exact ih (by omega) w

theorem chain (s : Size a c k n) (h : Base a c k n P)
    (kn : n+(0+2*r)=k) (nm : 3+2*m+4=n) :
    inside (joint a k P) (tip a P) m (header m (joint a k P)
      (outside n (slot a P) r 3))=1 := by
  have :=s.wide
  obtain ⟨t,f,p⟩:=relayPrefix (r:=r) s h.toReady (by omega) (t:=3) (by
    rw [show n+2*r+1=k+1 by omega];exact suffix _ _ _)
  have x:=descend (e3 (good a P)) s h.toReady (by omega) p
  rw [←nm] at x
  have y:=descend (e4 _) s h.toReady (i:=3+2*m+3) (by omega) x
  have z:=descend (e5 _) s h.toReady (i:=3+2*m+2) (by omega) y
  have w:=descend (e6 _) s h.toReady (i:=3+2*m+1) (by omega) z
  rw [f,header,nm,jointTop s h,
    jointRead s h (i:=3+2*m+3) (by omega) (by omega),
    jointRead s h (i:=3+2*m+2) (by omega) (by omega),
    jointRead s h (i:=3+2*m+1) (by omega) (by omega)]
  subst n
  exact walk s (by omega) h (by omega) w
#print axioms chain
end Relay
end
end Current.Wide.Arch

