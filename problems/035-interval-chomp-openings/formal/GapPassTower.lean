import GapPassWingPlay
import ZeroPassSealB
import CrestPassNeutral
import CoastPassLagOdd
import CoastPassBothEven
import CoastPassXMatch
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
variable {b : Nat}

theorem Wing.loss (s : Bounds a c k n) (p : Wing a c k n i P) : Loss a c off P := by
  have :=p.idx
  exact Wing.play s p (fun b e=>sealB (i:=i) s p.f (by omega) (by omega) (by omega) p.q b p.top e)

structure Tower (a c k n b : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  idx : 2≤b ∧ b+2≤n ∧ b%2=0
  q0 : P (3*a)
  q1 : P (3*a+1)
  q23 : 4≤b → P (3*a+2) ∧ P (3*a+3)
  miss : ¬P (3*a+b)
  sync : P (4*a) ↔ P (3*a+k+n)
  full : ∀ z,4*a<z → z<4*a+b → P z
  cap : ∀ z,4*a<z → P z → z<4*a+b ∨ (4*a+k+b<z ∧ z<5*a-1 ∧ 4*a+k+4<z)
  d : hs a P%2=1
  e : ys a k P%2=1

variable (s : Bounds a c k n) (p : Tower a c k n b P)
include s p

theorem Tower.mid (j) (l:n<j) (u:j≤k) : P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have e:=p.e;unfold ys at e
  obtain ⟨x,v,w,q⟩:=popPoint (show pop P (4*a+k+1) (5*a)≠0 by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a+k≤x by omega)
  exact covered s p.f q (by omega) (by omega)

theorem Tower.edge (m:P (4*a)) :
    Tower a c k n b (duo a c P (3*a+k+n) (4*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have t:=Narrow.toggle (a:=a) (by omega) (by omega) (p.sync.mp m) c
  have v:=Narrow.toggle (a:=a) (by omega) (by omega)
    (show cut a c P (3*a+k+n) (4*a) from ⟨m,by unfold D;omega⟩) c
  refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.idx,
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    fun h=>⟨⟨⟨(p.q23 h).1,by unfold D;omega⟩,by unfold D;omega⟩,
              ⟨⟨(p.q23 h).2,by unfold D;omega⟩,by unfold D;omega⟩⟩,
    fun w=>p.miss w.1.1,iff_of_false (fun w=>w.2 (.inl rfl)) (fun w=>w.1.2 (.inl rfl)),
    fun _ l u=>⟨⟨p.full _ l u,by unfold D;omega⟩,by unfold D;omega⟩,
    fun _ l w=>p.cap _ l w.1.1,?_,?_⟩
  · have :=p.d;unfold hs at this;unfold hs duo;omega
  unfold ys
  rw [popEq (Q:=P)]
  · exact p.e
  intro z l u
  exact ⟨fun t=>t.1.1,fun w=>by have :=p.cap z (by omega) w;exact ⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩

theorem Tower.holes (l:2≤j) (u:j<k+n) (q:P (3*a+j)) :
    hs a (cut a c P (3*a+j))%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.d;unfold hs at this ⊢
  rw [←Narrow.toggle (by omega) (by omega) q c];omega

theorem Tower.keep (l:2≤j) (u:j<k+n) (q:P (3*a+j))
    (z : ys a k (cut a c P (3*a+j))%2=1) :
    ∃ y,cut a c P (3*a+j) (3*a+y) ∧ 2≤y ∧ y<k+n ∧ (j=2 ∨ y=2 ∨ b=2) ∧
      ys a k (duo a c P (3*a+j) (3*a+y))%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  by_cases e:b=2
  · have tryIt {R : Board} (d : Tower a c k n b R) (m : ¬R (4*a)) (w:R (3*a+j))
        (o : ys a k (cut a c R (3*a+j))%2=1)
        (incl : ∀ z,R z → P z)
        (eq : ∀ z,4*a+k<z → z<5*a → (R z ↔ P z)) :
        ∃ y,cut a c P (3*a+j) (3*a+y) ∧ 2≤y ∧ y<k+n ∧ (j=2 ∨ y=2 ∨ b=2) ∧
          ys a k (duo a c P (3*a+j) (3*a+y))%2=1 := by
      have r : DuoPass.FifthHigh.Rail a c k R :=
        ⟨d.f,d.q0,d.q1,d.full _ (by omega) (by omega),by
          intro x t v
          have g:x≠4*a:=by rintro rfl;exact m t
          have :=d.cap x (by omega) t;omega⟩
      obtain ⟨i,t,v,g⟩:=neutral s (r.trim s (by omega) (by omega) (.inl (by omega)))
        (Tower.holes s d l u w) o (fun t=>d.miss (by rw [e];exact t.1))
      unfold Active at v
      have ne : i≠k+n:=by
        rintro rfl;exact m (d.sync.mpr (by rw [Nat.add_assoc];exact t.1))
      refine ⟨i,⟨incl _ t.1,t.2⟩,by omega,by omega,.inr (.inr e),?_⟩
      unfold ys duo
      rw [popEq (Q:=duo a c R (3*a+j) (3*a+i)) (by intro z l u;unfold duo cut;rw [eq z l u])]
      exact g
    by_cases h:P (4*a)
    · let R:=duo a c P (3*a+k+n) (4*a)
      have eq (z) (l:4*a+k<z) (u:z<5*a) : R z ↔ P z :=
        ⟨fun t=>t.1.1,fun w=>by have :=p.cap z (by omega) w;exact ⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
      refine tryIt (R:=R) (Tower.edge s p h) (fun t=>t.2 (.inl rfl))
        ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩ ?_ (fun _ t=>t.1.1) eq
      unfold ys
      rw [popEq (Q:=cut a c P (3*a+j)) (by intro z l u;unfold cut;rw [eq z l u])]
      exact z
    exact tryIt p h q z (fun _=>id) (fun _ _ _=>Iff.rfl)
  obtain ⟨y,py,ly,uy,ney,one⟩ : ∃ y,P (3*a+y) ∧ 2≤y ∧ y≤3 ∧ y≠j ∧ (j=2 ∨ y=2):=by
    by_cases h:j=2
    · exact ⟨3,(p.q23 (by omega)).2,by omega⟩
    exact ⟨2,(p.q23 (by omega)).1,by omega⟩
  refine ⟨y,⟨py,by unfold D;omega⟩,ly,by omega,by omega,?_⟩
  unfold ys
  rw [popEq (Q:=cut a c P (3*a+j))]
  · exact z
  intro v p₁ p₂
  exact ⟨fun t=>t.1,fun t=>⟨t,by have :=p.cap v (by omega) t.1;unfold D;omega⟩⟩

#print axioms Wing.loss
#print axioms Tower.keep
end
end Screen.Coast.GapPass
