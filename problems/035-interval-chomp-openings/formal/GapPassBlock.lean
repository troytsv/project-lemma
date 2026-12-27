import GapPassBlockCross
namespace Screen.Coast.Cross.Block
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open CrestPass

open GapPass
variable {ℓ : Nat}

theorem Late.loss (s:Bounds a c k n) (p:Late a c n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a+n) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,d⟩
    by_cases q:x≤3*a
    · exact Narrow.allLow s p.f ((p.q 0 (by omega)).mpr (by omega))
        ((p.q 1 (by omega)).mpr (by omega)) ((p.q _ (by omega)).mpr (by omega)) _ q ⟨l,d⟩
    by_cases w:5*a<x
    · obtain ⟨y,j,u,py,e⟩:=popOther (by omega) (p.cap _ l) l p.be
      have :=p.cap _ l
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) l
        (fun p=>p.1.2 (.inl rfl)) (5*a+n) (p.cap _ l)
      exact (Interval.recursion.mp d).2 ⟨y,⟨py,by unfold D;omega⟩,ih _ (t ▸ dec)
        (p.high s (by omega) (by omega) l py e) rfl⟩
    by_cases z:x=5*a
    · subst x;exact ((p.first s).flip (by unfold D;omega)).reject ⟨l,d⟩
    have :=p.bound s l
    by_cases r:4*a<x
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤x by omega)
      exact ((p.cross s (t:=n+j) (x:=j) (by omega) (by omega) (by omega) (by omega) (by omega)).flip
        (by unfold D;omega)).reject ⟨l,d⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases e:i=1
    · subst i;exact (p.first s).reject ⟨l,d⟩
    by_cases e:i=2
    · subst i;exact ((p.inner s (i:=3) (by omega) (by omega)).flip (by unfold D;omega)).reject ⟨l,d⟩
    by_cases e:i<n
    · exact (p.inner s (by omega) e).reject ⟨l,d⟩
    have :=(p.q _ (by omega)).mp l
    exact (p.cross s (x:=1) (by omega) (by omega) (by omega) (by omega) (.inl rfl)).reject ⟨l,d⟩

theorem loss (s:Bounds a c k n) (f:Room a c (3*a) P) (b : ℓ=n ∨ ℓ=n-2)
    (q : ∀ t,t≤a→(P (3*a+t) ↔ t≠ℓ))
    (x : ∀ z,4*a<z → z≤5*a → (P z ↔ z<4*a+ℓ ∨ 4*a+k+ℓ<z))
    (cap : ∀ z,P z→z<5*a+ℓ) (p : pop P (5*a+1) (5*a+ℓ)%2=0)
    (g : ℓ=n → ¬P (5*a+1)) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have h:P (5*a):=(x _ (by omega) (by omega)).mpr (by omega)
  have z:P (4*a+0):=by rw [show 4*a+0=3*a+a by omega];exact (q _ (by omega)).mpr (by omega)
  rcases b with rfl|rfl
  · refine Late.loss s ⟨f,q,?_,h,cap,p,g rfl⟩
    intro j u;by_cases e:j=0
    · subst j;exact iff_of_true z (by omega)
    rw [x _ (by omega) (by omega)];omega
  refine GapPass.wide s (i:=n-2) ⟨f,by omega,q,?_,h,cap,p⟩
  intro j u;by_cases e:j=0
  · subst j;exact iff_of_true z (by omega)
  rw [x _ (by omega) (by omega)];omega

#check loss
#print axioms Late.loss
#print axioms loss
end
end Screen.Coast.Cross.Block
