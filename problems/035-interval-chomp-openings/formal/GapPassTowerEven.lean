import GapPassTowerExit
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
variable {b : Nat}

def LowCap (a c k n : Nat) :=
  ∀ {P}, Room a c (3*a) P → P (3*a) → ¬P (3*a+1) →
    (∀ j, n<j → j≤k → P (3*a+j)) →
    (∀ x, P x → 4*a<x → 4*a+k<x ∧ x<5*a) → pop (CrestPass.hole a P) 1 (a+1)%2=0 →
    pop P (4*a+k+1) (5*a)%2=0 → (P (4*a) ↔ P (3*a+(k+n))) →
    ¬P (4*a+(k+n)) → Loss a c off P

variable (s : Bounds a c k n) (p : Tower a c k n b P)
include s p

theorem Tower.toEven (l:2≤j) (u:j<k+n) (q:P (3*a+j))
    (o : ys a k (cut a c P (3*a+j))%2=0) : Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have r : b<j:=by
    apply Classical.byContradiction;intro d
    unfold ys at o
    rw [popEq (Q:=P) (by
      intro z l u;exact ⟨fun t=>t.1,fun w=>⟨w,by have :=p.cap _ (by omega) w;unfold D;omega⟩⟩)] at o
    have :=p.e;unfold ys at this;omega
  let T:=duo a c P (3*a+j) (4*a+1)
  have fT:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have q0:T (3*a):=⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have q1:T (3*a+1):=⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩
  have eq (z) (v:z≤4*a):T z ↔ P z ∧ z≠3*a+j:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have d:Narrow.even a T:=by
    unfold Narrow.even
    rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+j))) (by
      intro z l u;unfold CrestPass.hole;exact not_congr (and_iff_left (by unfold D;omega)))]
    exact Tower.holes s p l u q
  have e:pop T (4*a+2) (4*a+n+1)%2=0:=by
    rw [Narrow.Tandem.stripCount T (b:=4*a+2) (t:=4*a+b) (by omega) (by omega) (by omega)]
    · omega
    intro z h v
    exact ⟨fun w=>by have :=p.cap z (by omega) w.1.1;omega,
      fun w=>⟨⟨p.full _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩
  have m (z) (v:n<z) (w:z≤k) (h:z≠j) : T (3*a+z):=
    (eq _ (by omega)).mpr ⟨Tower.mid s p z v w,by omega⟩
  refine ⟨q,⟨p.full _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  by_cases mid:n<j ∧ j≤k
  · refine Narrow.xEven (P:=T) s fT q0 q1 ?_ e d
      (maxTwo (i:=j) (j:=j) (fun z v w h=>.inl (Classical.byContradiction fun d=>h (m _ v (by omega) d))))
    intro z h
    by_cases v:z≤4*a
    · exact .inl v
    have :=p.cap z (by omega) h.1.1;have d:=h.1.2;have w:=h.2;unfold D at d w;omega
  refine Narrow.bothEven (P:=T) s fT q0 q1 ?_ ?_ e ?_ d (fun _ v w=>m _ v w (by omega))
    ⟨b,by omega,by omega,fun w=>p.miss w.1.1⟩
  · rw [eq _ (by omega),eq _ (by omega),and_iff_left (by omega),and_iff_left (by omega)];exact p.sync
  · intro z h
    by_cases v:z≤4*a
    · exact .inl v
    have :=p.cap z (by omega) h.1.1;have w:=h.2;unfold D at w;omega
  rw [popEq (Q:=cut a c P (3*a+j)) (by intro z l u;exact and_iff_left (by unfold D;omega))]
  exact o

theorem Tower.yPair (h:LowCap a c k n) (l:4*a+k<x) (u:x<5*a) (q:P x) :
    Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have :=p.cap x (by omega) q
  let T:=duo a c P (3*a+1) x
  have eq (z) (v:3*a+1<z) (w:z≤4*a) : T z ↔ P z:=
    ⟨fun z=>z.1.1,fun z=>⟨⟨z,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨p.q1,⟨q,by unfold D;omega⟩,h (P:=T) (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩ (fun g=>g.1.2 (.inl rfl))
    (fun _ v w=>(eq _ (by omega) (by omega)).mpr (Tower.mid s p _ v w)) ?_ ?_ ?_ ?_ ?_⟩
  · intro z w e
    have :=p.cap z e w.1.1;have t:=w.1.2;unfold D at t;omega
  · rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+1))) (by
      intro z l u;unfold CrestPass.hole;exact not_congr (and_iff_left (by unfold D;omega))),
      ←Narrow.toggle (by omega) (by omega) p.q1 c]
    have :=p.d;unfold hs at this;omega
  · have z:=popDrop (P:=P) (Q:=T) (show 4*a+k+1≤x by omega) u q (by
      intro w v t
      exact ⟨fun d=>⟨d.1.1,by have :=d.2;unfold D at this;omega⟩,
        fun d=>⟨⟨d.1,by have :=p.cap _ (by omega) d.1;unfold D;omega⟩,by unfold D;omega⟩⟩)
    have :=p.e;unfold ys at this;omega
  · rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),←Nat.add_assoc];exact p.sync
  intro g;have :=p.cap _ (by omega) g.1.1;omega

#print axioms Tower.toEven
#print axioms Tower.yPair
end
end Screen.Coast.GapPass
