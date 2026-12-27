import GapPassTowerPlay
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
variable {b : Nat}

structure Height (a c k n b : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  idx : 5≤b ∧ b+2≤n
  q0 : P (3*a)
  q1 : P (3*a+1)
  q23 : 4≤b → P (3*a+2) ∧ P (3*a+3)
  miss : ¬P (3*a+b)
  sync : P (4*a) ↔ P (3*a+k+n)
  first : P (4*a+1)
  points : pop P (4*a+1) (4*a+n+1)%2=1
  cap : ∀ z,4*a<z → P z → z<4*a+b ∨ (4*a+k+b<z ∧ z<5*a-1 ∧ 4*a+k+4<z)
  d : hs a P%2=1
  e : ys a k P%2=1

variable (s : Bounds a c k n) (p : Height a c k n b P)
include s p

theorem Height.mid (j) (l:n<j) (u:j≤k) : P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have e:=p.e;unfold ys at e
  obtain ⟨x,v,w,q⟩:=popPoint (show pop P (4*a+k+1) (5*a)≠0 by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a+k≤x by omega)
  exact covered s p.f q (by omega) (by omega)

theorem Height.edge (m:P (4*a)) :
    Height a c k n b (duo a c P (3*a+k+n) (4*a)) := by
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
    ⟨⟨p.first,by unfold D;omega⟩,by unfold D;omega⟩,?_,
    fun _ l w=>p.cap _ l w.1.1,?_,?_⟩
  · rw [popEq (Q:=P) (by intro x l u; rw [duo_eq];unfold Gone D;exact and_iff_left (by omega))];exact p.points
  · have :=p.d;unfold hs at this;unfold hs duo;omega
  unfold ys
  rw [popEq (Q:=P)]
  · exact p.e
  intro z l u
  exact ⟨fun t=>t.1.1,fun w=>by have :=p.cap z (by omega) w;exact ⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩

theorem Height.holes (l:2≤j) (u:j<k+n) (q:P (3*a+j)) :
    hs a (cut a c P (3*a+j))%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.d;unfold hs at this ⊢
  rw [←Narrow.toggle (by omega) (by omega) q c];omega

theorem Height.keep (l:2≤j) (u:j<k+n) (_q:P (3*a+j))
    (z : ys a k (cut a c P (3*a+j))%2=1) :
    ∃ y,cut a c P (3*a+j) (3*a+y) ∧ 2≤y ∧ y<k+n ∧ (j=2 ∨ y=2 ∨ b=2) ∧
      ys a k (duo a c P (3*a+j) (3*a+y))%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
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


#print axioms Height.keep
end
end Screen.Coast.GapPass

