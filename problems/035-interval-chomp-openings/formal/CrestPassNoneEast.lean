import CrestPassNoneMiddle
import CrossSuffix
import CrestPassFifthDesk
import ZeroPass
namespace Screen.Coast
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j x y z b : Nat} {P Q : Board}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
namespace Slack
open Screen.Coast.Narrow.Shore Screen.DuoPass.FifthHigh

def FirstEven (a c m : Nat) := ∀ P, Lower a c P → Head a m P →
  pop P (4*a+2) (5*a+1)%2=0 → Loss a c off P

variable (s : Bounds a c k m) (B : Frame a c k m P)
include s B
variable (w : FirstEven a c m)
include w

theorem east (l:4*a+2≤x) (u:x<5*a) (p:P x) :
    Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=s.odd
  have nx:=(B.row _ (by omega) u).mp p
  let R:=duo a c P x (4*a+1)
  have keep(z) (l:2*a≤z) (u:z≤4*a):R z :=
    ⟨⟨B.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have f:Room a c (4*a) R:=⟨(B.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>keep _ l (by omega)⟩
  have stop(z) (q:R z) : z<5*a := by
    have :=B.cap _ q.1.1;have g:=q.2;unfold D at g
    have :z≠5*a:=by intro b;subst z;exact B.zero q.1.1
    omega
  have row(z) (l:4*a≤z) (u:z<5*a):R z ↔ z≠4*a+1 ∧ z≠4*a+k+3 ∧ z≠x := by
    unfold R duo cut;rw [B.row _ l u];unfold D;omega
  have d : pop R (4*a+2) (5*a)%2=0 := by
    have e := complement R (4*a+2) (5*a)
    have t:=Incline.double (i:=x) (x:=4*a+k+3) (P:=fun z=>¬R z)
      l u (by omega) (by omega) nx (by intro z l u;rw [row _ (by omega) u];omega)
    omega
  refine ⟨p,⟨(B.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,show Loss a c off R from ?_⟩
  by_cases e:x=4*a+2
  · subst x
    have t:Desk a c 0 R:=by
      refine ⟨f,stop,fun i v=>by rw [row _ (by omega) (by omega)];omega,?_⟩
      rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),
        pop0 (r:=4*a+3) (by intro z l u h;have :=(row _ (by omega) (by omega)).mp h;omega)] at d
      omega
    refine zeroLoss s.toSize s.e s.l s.w (zero s.toSize s.e s.l s.w) t (b:=2)
      ⟨by omega,by omega,by omega,by intros;omega,?_,?_⟩ ?_
    · intro j l u _;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
    · intro j l u _;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
    unfold XEven;rw [popfull (by intro z l u;exact (row _ (by omega) (by omega)).mpr (by omega))];omega
  refine w R ⟨⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩,
    fun z l u=>keep _ (by omega) u,?_⟩ ?_ ?_
  · intro z q;have :=stop _ q;have h:=q.2;unfold D at h;omega
  · intro z l u _ first
    have h: R (4*a+2):=(row _ (by omega) (by omega)).mpr (by omega)
    have :z≤2:=Nat.le_of_not_gt fun t=>first 2 (by omega) t h
    omega
  rw [grow _ (by omega),bit0 (show ¬R (5*a) from fun h=>B.zero h.1.1),Nat.add_zero]
  exact d

theorem loss : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction b : count P (6*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases l:x≤4*a
    · exact lower s B _ l ⟨p,d⟩
    by_cases t:x=4*a+1
    · subst x;exact ((east s B w (x:=4*a+2) (by omega) (by omega)
        ((B.row _ (by omega) (by omega)).mpr (by omega))).flip (by unfold D;omega)).reject ⟨p,d⟩
    by_cases u:x<5*a
    · exact (east s B w (by omega) u p).reject ⟨p,d⟩
    by_cases e:x=5*a+1
    · subst x;exact ((firstPair s B).flip (by unfold D;omega)).reject ⟨p,d⟩
    have :x≠5*a:=by intro h;subst x;exact B.zero p
    obtain ⟨y,q,g⟩:=cyclePair s B p (by omega)
    have :=B.cap _ p
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (6*a) (by omega)
    exact (Interval.recursion.mp d).2 ⟨_,q,ih _ (b ▸ dec) g rfl⟩

omit s B w in
theorem complete (s : Bounds a c k m) (g : FirstEven a c m) : Screen.Coast.none a c k m :=
  fun p=>loss s (beginAt s p) g

#print axioms east
#print axioms complete

end Slack
end
end Screen.Coast
