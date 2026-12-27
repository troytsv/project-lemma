import GapPassHomeGuard
import CoastPassLagShape
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shade
open ZeroRead
open ZeroRead.Spur

structure Column (a c k n i b:Nat) (P:Board) : Prop extends RailQ a c k n i P where
  idx:2≤b ∧ b≤i ∧ b%2=0
  base:∀ t,t<b → P (3*a+t)
  top:∀ z,4*a<z → (P z ↔ z<4*a+b)

variable (s:Bounds a c k n) (p:RailQ a c k n i P)
include s p

theorem RailQ.peel (h:P x) (l:3*a+2≤x) (u:x<4*a)
    (idx:2≤b ∧ b≤i ∧ b%2=0)
    (top:∀ z,4*a<z → (cut a c P x z ↔ z<4*a+b)):
    Answer a c P x (4*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.pref.il;have :=p.u
  let T:=duo a c P x (4*a+1)
  have v (z) (g:4*a<z): T z ↔ 4*a+2≤z ∧ z<4*a+b:=by
    unfold T duo;rw [cut,top _ g];unfold D;omega
  refine ⟨h,(top _ (by omega)).mpr (by omega),xEven (P:=T) s (kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (Narrow.oddPlus (by omega) (by omega) h (by omega) p.e c) ?_⟩
  · intro z q;by_cases g:4*a<z
    · have :=(v z g).mp q;omega
    omega
  · rw [Tandem.stripCount T (by omega:4*a+2≤4*a+2) (by omega:4*a+2≤4*a+b) (by omega)
      (fun _ l _=>v _ (by omega))];omega
  obtain ⟨y,m⟩:=p.mid
  apply maxTwo (i:=y) (j:=x-3*a)
  intro z t r d;apply Classical.byContradiction;intro g
  exact d ⟨⟨m _ (by omega) (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem RailQ.pivot (idx:2≤b ∧ b≤i ∧ b%2=0) 
    (top:∀ z,4*a<z → (P z ↔ z<4*a+b)) (g:P x) (l:4*a<x):
    Answer a c P (3*a+(k+n)) x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.pref.il;have :=p.u
  let T:=duo a c P (3*a+(k+n)) x
  have :=(top _ l).mp g
  have v (z) (r:4*a<z):T z ↔ z<4*a+b ∧ z≠x:=by
    unfold T duo cut D;rw [top _ r];omega
  refine ⟨p.last,⟨g,by unfold D;omega⟩,xMatch (P:=T) s (kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_ ?_
    (Narrow.oddPlus (by omega) (by omega) p.last l p.e c) ?_⟩
  · rw [Nat.add_assoc];exact iff_of_false (fun w=>p.absent w.1.1) (fun w=>w.1.2 (.inl rfl))
  · intro z q;by_cases r:4*a<z
    · have :=(v _ r).mp q;omega
    omega
  · have h:=popDrop (Q:=T) (by omega:4*a+1≤x) (by omega:x<4*a+n+1) g
      (by intro z l u;rw [top _ (by omega),v _ (by omega)])
    rw [Tandem.stripCount P (by omega:4*a+1≤4*a+1) (by omega:4*a+1≤4*a+b) (by omega)
      (by intro z l r;rw [top _ (by omega)];omega)] at h;omega
  obtain ⟨y,m⟩:=p.mid
  apply maxTwo (i:=y) (j:=y)
  intro z t r d;apply Classical.byContradiction;intro g
  exact d ⟨⟨m _ (by omega) (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩

#print axioms RailQ.peel
#print axioms RailQ.pivot
end Shade
end
end Screen.DuoPass.Film
