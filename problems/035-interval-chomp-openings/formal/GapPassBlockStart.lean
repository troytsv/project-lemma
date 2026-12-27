import CoastPassXOrd
import GapPassComplete
namespace Screen.Coast.Cross.Block
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open CrestPass

open GapPass
variable {ℓ : Nat}

structure Late (a c n:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  q:∀ z,z≤a → (P (3*a+z) ↔ z≠n)
  top:∀ z,z<a → (P (4*a+z) ↔ z<n)
  b:P (5*a)
  cap:∀ z,P z → z<5*a+n
  be:pop P (5*a+1) (5*a+n)%2=0
  no1:¬P (5*a+1)

variable (s : Bounds a c k n) (p : Late a c n P)
include s p

theorem Late.bound (h:P z) : z<4*a+n ∨ 5*a≤z ∧ z<5*a+n :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.cap z h
  by_cases l:4*a≤z ∧ z<5*a
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l.1
    have :=(p.top _ (by omega)).mp h;omega
  omega

theorem Late.debt : pop (CrestPass.hole a P) 1 (a+1)=1 :=
  popSingle (x:=n) (by have :=s.l;omega) (by have :=s.offset;have :=s.sum;omega)
    (fun h=>(p.q _ (by have :=s.offset;have :=s.sum;omega)).mp h rfl)
    (by intro z l u h;unfold CrestPass.hole at h;rw [p.q _ (by omega)] at h;omega)

theorem Late.inner (l:3≤i) (u:i<n) : Answer a c P (3*a+i) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have b:=p.no1
  let T:=duo a c P (3*a+i) (3*a+2)
  have q (z) (e:z≤a) : T (3*a+z) ↔ z≠i ∧ z≠n ∧ z≠2 := by
    unfold T duo cut D;rw [p.q _ e];omega
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    stable (P:=T) s (v:=false) ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
      (q 0 (by omega)).mpr (by omega),(q 1 (by omega)).mpr (by omega),
      mt (q 2 (by omega)).mp (by omega),mt (q n (by omega)).mp (by omega),
      fun _ l u=>(q _ (by omega)).mpr (by omega),by simp,?_,?_⟩⟩
  · have d:=popDrop (P:=fun _=>True) (Q:=GapPass.row a T) (by omega : 3≤i) (by omega : i<n)
      trivial (by intro z l u;unfold GapPass.row;rw [q z (by omega),true_and];omega)
    rw [popfull (P:=fun _=>True) (fun _ _ _=>trivial)] at d
    change _=0;omega
  intro z
  unfold T duo cut D
  by_cases v:z<a
  · rw [p.top z v];omega
  by_cases e:z=a
  · rw [e,show 4*a+a=5*a by omega]
    exact iff_of_true ⟨⟨p.b,by omega⟩,by omega⟩ (by omega)
  apply iff_of_false _ (by simp only [Bool.false_eq_true,and_false,or_false];omega)
  intro h;have :=p.cap _ h.1.1
  exact b ((show 4*a+z=5*a+1 by omega) ▸ h.1.1)


theorem Late.first : Answer a c P (3*a+1) (5*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let T:=duo a c P (3*a+1) (5*a)
  have q (z) (e:z≤a) : T (3*a+z) ↔ z≠1 ∧ z≠n := by
    unfold T duo cut D;rw [p.q _ e];omega
  have cap (z) (h:T z):z≤4*a:=by have :=p.bound s h.1.1;unfold T duo cut D at h;omega
  have d:=(p.q 1 (by omega)).mpr (by omega)
  refine ⟨d,⟨p.b,by unfold D;omega⟩,
    DuoPass.FifthHigh.paired s (P:=T) (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ((q 0 (by omega)).mpr (by omega)) (fun t=>t.1.2 (.inl rfl))
    (fun _ l u=>(q _ (by omega)).mpr (by omega)) (fun _ t r=>by have :=cap _ t;omega)
    (Narrow.oddPlus (by omega) (by omega) d (by omega) (by rw [p.debt s]) c)
    ?_ ?_ (fun t=>by have :=cap _ t;omega)⟩
  · rw [pop0 (by intro z l u t;have :=cap _ t;omega)]
  rw [show 4*a=3*a+a by omega,q _ (by omega),q _ (by omega)];omega

#print axioms Late.inner
#print axioms Late.first
end
end Screen.Coast.Cross.Block
