import CrossPlay
import CoastPassDock
import CoastPassMiddle
import DuoPassSeed
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem onBoard (s:Bounds a c k n) (v:kinds n i j b) (cap:∀ t, W t→t<b)
    (zero:W 0 ↔ j≤n) (d:pop W 1 b%2=1 ↔ hard n j b) :
    Loss a c off (back a c i (k+j) W) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have h:=v;unfold kinds at h
  have r:=Wing.supported (x:=i) (y:=k+j) (Q:=W) s (by omega) (by omega) (by
    intro z p;have :=cap _ p;omega)
  refine play s (i:=i) (j:=j) (b:=b) ⟨r.floor,v,?_,?_,?_⟩
  · intro z l u;unfold back;rw [and_iff_right (prepared s z (by omega))]
    by_cases e:z=5*a
    · subst z;rw [Nat.sub_self,zero];omega
    omega
  · rintro z (p|⟨u,p⟩)
    · omega
    have :=cap _ p;omega
  rw [DuoPass.popShift (Q:=W) _ _ _ (by intro t _ _;unfold back;rw [Nat.add_sub_cancel_left];simp [Nat.le_add_right];omega)]
  exact d

theorem onFull (s:Bounds a c k n) (v:kinds n i j b) (l:1≤r) (u:r≤b)
    (e:j≤n) (z:r%2=b%2) :
    Loss a c off (back a c i (k+j) (fun t=>t<r)) := by
  refine onBoard (b:=b) s v (by intros;omega) (by omega) ?_
  rw [popRestrict (P:=fun _=>True) (t:=r) u (by intro _ _ _;rw [true_and]),
    popfull (by intros;trivial)]
  unfold hard;omega

theorem simple (s:Bounds a c k n) : Simple a c k n := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine ⟨fun j l u=>middleOnly s (by omega) (by omega),?_,?_,?_,?_,?_⟩
  · intro i j l o h
    by_cases e:i=1
    · subst i;exact middleOnly s (by omega) (by omega)
    exact onFull (b:=i) s (.inl ⟨by omega,by omega,o,h,rfl⟩) (by omega) (by omega) (by omega) rfl
  · exact onFull (b:=n-2) s (.inr (.inl ⟨rfl,rfl,rfl⟩)) (by omega) (by omega) (by omega) rfl
  · exact onFull (b:=n) s (.inr (.inr ⟨rfl,by omega,by omega,rfl⟩)) (by omega) (by omega) (by omega) rfl
  · intro j l u;exact onFull (b:=n) s (.inr (.inr ⟨rfl,l,by omega,rfl⟩)) (by omega) (by omega) u (by omega)
  intro j l u
  have replace (W:Board) : back a c n a W=back a c n (k+(n+1)) W:=congrArg (fun z=>back a c n z W) (by omega:a=k+(n+1))
  rw [replace]
  refine onBoard (j:=n+1) (b:=n) s (.inr (.inr ⟨rfl,by omega,by omega,rfl⟩)) (by intros;omega) (by omega) ?_
  let W:Board:=fun t=>1≤t ∧ (t<n-2 ∨ t=j)
  let x:=if j=n-1 then n-2 else n-1
  have g:=Wing.Front.countSlot (P:=W) (x:=x) (Nat.le_refl _) (by omega:1≤n) (Nat.le_refl _)
    (by intro z l u;unfold W x;split <;> omega)
  change pop W 1 n%2=1 ↔ hard n (n+1) n
  unfold hard
  unfold x at g;split at g <;> split at g <;> omega

#print axioms simple
end
end Screen.Coast.Cross
