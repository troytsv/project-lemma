import NearLineMiddleFlexCTallPivot
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Tall
open Anchor.Reserve Switch
variable {u v q d : Nat}

theorem noX (s : Size a c) (f : Flex a c (a-4) P) (tr : Run3 a c P) :
    Quiet a c P (3*a-1) := by
  have := s.width;have := s.offset;have := s.even
  let Q := duo a c P (3*a-1) (a+(c-2))
  have bound : ∀ z, Q z → z<2*a+(c-2) ∨ 3*a+(c-2-(c-1))≤z ∧ z<3*a+(c-2) := by
    intro z h
    have := h.1.2;have := h.2;unfold D at *;omega
  have row : ∀ z, 2*a≤z → z<2*a+(c-2) → Q z := by
    intro z l h;exact ⟨⟨f.before s l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  apply refute (y:=a+(c-2))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  refine (common s).mid (P:=Q) (j:=c-2) (duoFrame f.toFrame (by omega) (by omega)) (by omega)
    (by unfold k;omega) ?_ (fun _ j=>row _ (by omega) (by omega)) bound ?_ ?_ ?_
  · intro z j;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull row,
      pop0 (by intro z l h p;have := bound _ p;omega)]
    omega
  · rw [popEq (Q:=P) (fun z j w=>by unfold Q;rw [duoEq,and_iff_left (by unfold D;omega)])]
    exact runCount tr
  rw [pop0 (by intros;omega)]

def Here (a c : Nat) (P : Board) := Four a c (a-4) P ∧ Run3 a c P ∧ ¬Bad a c P

theorem firstPlay (s : Size a c) (f : Four a c (a-4) P) (tr : Run3 a c P)
    (d : P (3*a)) (b : j<c-2) (odd : j%2=1)
    (all : ∀ z,3*a≤z → z≤3*a+j → P z)
    (n : ¬Bad a c (cut a c P (3*a+j)))
    (ih : ∀ Q, weight a c Q<weight a c P → Here a c Q → Loss a c off Q) :
    Quiet a c P (3*a+j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨f,z,y,x,m⟩:=f
  let Q := duo a c P (3*a+j) (3*a)
  have low : ∀ i,3*a≤i → i<3*a+(c-2) → (Q i ↔ P i ∧ i≠3*a ∧ i≠3*a+j) := by
    intro i l u;unfold Q;rw [duoEq];unfold D;exact and_congr_right (fun _=>by omega)
  have r : Run3 a c Q := reroute tr (by omega : 3*a<3*a+j) (by omega) (by omega) all low
  have first := dPop (c:=c) (a:=a) (l:=3*a) (r:=3*a+(c-2))
    (by omega) (by omega) (by omega) (all (3*a+j) (by omega) (by omega))
  have keep0 : cut a c P (3*a+j) (3*a) := ⟨d,by unfold D;omega⟩
  have second :=dPop (c:=c) (a:=a) (l:=3*a) (r:=3*a+(c-2)) (by omega) (by omega) (by omega) keep0
  apply refute (y:=3*a)
  refine ⟨keep0,ih Q (by unfold Q weight duo;omega) ⟨⟨?_,fun p=>z p.1.1,fun p=>y p.1.1,
    ⟨⟨x,by unfold D;omega⟩,by unfold D;omega⟩,fun h p=>m h p.1.1⟩,r,?_⟩⟩
  · exact keep s (keep s f (by unfold Spike;omega)) (by unfold Spike;omega)
  apply belowBad s n
  intro x l h;exact and_iff_left (by unfold D;omega)

theorem moving (s : Size a c) (fl : FlankLaw a c) (dl : DryLaw a c)
    (f : Four a c (a-4) P) (tr : Run3 a c P)
    (ih : ∀ Q, weight a c Q<weight a c P → Here a c Q → Loss a c off Q)
    (b : j<c-2) (p : P (3*a+j)) :
    Quiet a c P (3*a+j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have q :=keep s f.1 (x:=3*a+j) (by unfold Spike;omega)
  by_cases bad : Bad a c (cut a c P (3*a+j))
  · exact fun w=>badWin s q bad w.2
  by_cases g : j=1 ∧ P (3*a)
  · apply firstPlay s f tr g.2 b (by omega) _ bad ih
    intro z l h;by_cases e : z=3*a
    · exact e.symm ▸ g.2
    exact (show z=3*a+j by omega).symm ▸ p
  let Q:=duo a c P (3*a+j) (3*a-1)
  have fq : Flex a c (a-4) Q := keep s q (by unfold Spike;omega)
  have n : ¬Bad a c Q := by
    apply belowBad s bad
    intro z l h;exact and_iff_left (by unfold D;omega)
  have low : ∀ i,3*a≤i → i<3*a+(c-2) → (Q i ↔ P i ∧ i≠3*a+j) := by
    intro i l u;unfold Q;rw [duoEq];unfold D;exact and_congr_right (fun _=>by omega)
  obtain ⟨odd,h⟩:=pivot s tr b p n low
  rcases h with r|⟨o,all⟩
  case inr => exact firstPlay s f tr (all _ (by omega) (by omega)) b o all bad ih
  obtain ⟨f,z,y,x,m⟩:=f
  apply refute (y:=3*a-1)
  refine ⟨⟨x,by unfold D;omega⟩,?_⟩
  change Loss a c off Q
  have z' : ¬Q (3*a-3) := fun v=>z v.1.1
  have y' : ¬Q (3*a-2) := fun v=>y v.1.1
  have x' : ¬Q (3*a-1) := fun v=>v.2 (.inl rfl)
  have m' : ¬Q (4*a-5) := fun v=>m rfl v.1.1
  by_cases d : Q (3*a)
  · have d1 := head (x:=3*a) tr (by omega) d.1.1
    have two : Q (3*a+1) := (low _ (by omega) (by omega)).mpr
      ⟨d1,fun e=>g ⟨by omega,d.1.1⟩⟩
    exact capZero s fl fq z' y' x' m' n odd r (.inr (iff_of_true d two))
  refine dl ⟨fq.toCore,z',y',d,fq.pin,fun _=>m',fq.roof⟩ fq.wide x' ?_ n
  unfold weight at odd
  rw [Gap.add _ (j:=3*a+1) (by omega) (by omega),
    pop0 (by intro z l h;rw [show z=3*a by omega];exact d)] at odd
  omega

theorem fourLaw (s : Size a c) (fl : FlankLaw a c) (dl : DryLaw a c)
    (rl : RunLaw a c) (cl : CanLaw a c) (f : Four a c (a-4) P) (tr : Run3 a c P)
    (n : ¬Bad a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  induction e : weight a c P using Nat.strongRecOn generalizing P with
  | ind v ih =>
    have step : ∀ Q, weight a c Q<weight a c P → Here a c Q → Loss a c off Q :=
      fun Q h g=>ih _ (by omega) g.1 g.2.1 g.2.2 rfl
    exact assemble s fl f.1 f.2.1 n
      (fun _ l h d=>rl f.1.toCore l h d ⟨_,by omega,tr⟩)
      (fun q=>False.elim (q f.2.2.2.1))
      (fun _ l=>fourNear s cl f tr l)
      (fun p=>f.2.2.1 p.1) (noX s f.1 tr)
      (fun p=>f.2.2.2.2 rfl p.1)
      (fun _ l p=>moving s fl dl f tr step l p)

#print axioms moving
#print axioms fourLaw
end Tall
end
end NearPass.Index
