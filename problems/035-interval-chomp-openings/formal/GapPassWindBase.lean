import GapPassWindHigh
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}

variable {u:Nat} {g:Bool}
variable (s:Bounds a c k n) (p:State a c k n h r P)
include s p

def bare (a:Nat) (P:Board):Board:=fun x=>P x ∧ x<4*a

theorem State.floor : Loss a c off (bare a P) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  apply State.plain s p
  refine ⟨⟨⟨fun _ q=>p.f.ok.1 _ q.1,?_⟩,?_⟩,fun _ h=>h.2,?_,?_,?_,?_⟩
  · rintro y ⟨q,r⟩ x g u d
    exact ⟨p.f.ok.2 _ q x g u d,by omega⟩
  · intro x l u;exact ⟨p.f.gen _ l u,by omega⟩
  · intro j u;unfold bare;rw [p.row _ (by omega) (by omega)];simp;omega
  · intro j u;unfold bare;rw [p.low j u];simp;omega
  · intro j l r;unfold bare;rw [p.row _ (by omega) (by omega)];omega
  intro j l r;unfold bare;exact and_congr_right fun _=>by simp;omega

theorem State.inherit (px:P x) (kills:∀ z,P z → 4*a≤z → D a c x z) :
    ¬goodAt a c off P x := by
  have e : cut a c P x = cut a c (bare a P) x:=by
    funext z;apply propext
    exact ⟨fun h=>⟨⟨h.1,Nat.lt_of_not_ge (fun l=>h.2 (kills _ h.1 l))⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
  by_cases v:x<4*a
  · exact fun q=>(Interval.recursion.mp (State.floor s p)).2 ⟨x,⟨px,v⟩,by rw [←e];exact q.2⟩
  have :=p.cap x px (by omega)
  have g:=popSingle (l:=4*a+k+1) (r:=5*a) (by omega) (by have :=s.sum;have :=s.offset;have :=p.idx;omega)
    px (fun z l u h=>by have :=kills z h (by omega);unfold D at this;omega)
  have e:=p.parity;unfold ys at e;omega

theorem State.large (v:P z) (l:4*a≤z) : 7≤h := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have x:=p.cap _ v l
  apply Nat.le_of_not_gt;intro t
  have eq:=popSingle (l:=4*a+k+1) (r:=5*a) (by omega) (by omega) v
    (fun z' l _ w=>by have :=p.cap _ w (by omega);omega)
  have e:=p.parity;unfold ys at e;omega

theorem State.d2 (b:7≤h) : Answer a c P (3*a) (2*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  refine ⟨(p.low 0 (by omega)).mpr (by omega),
    ⟨(p.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    State.zero s p b ⟨(p.f.keep s.toSize (by omega)).keep s.toSize (by omega),?_,?_,?_,?_,?_⟩⟩
  · intro z e;apply Nat.lt_of_not_ge;intro t
    have :=p.cap _ e.1.1 t;have :=e.2;unfold D at this;omega
  · intro j t;unfold duo cut D;rw [p.row _ (by omega) (by omega)];simp;omega
  · intro j t;unfold duo cut D;rw [p.low _ t];simp;omega
  · intro j l u;unfold duo cut D;rw [p.row _ (by omega) (by omega)];omega
  intro j l u;unfold duo cut D;rw [and_assoc];exact and_congr_right fun _=>by simp;omega

#print axioms State.floor
#print axioms State.d2
end Wind
end
end Screen.Coast.GapPass
