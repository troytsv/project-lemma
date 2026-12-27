import CrestPassForkLong
import CoastPassXMatch

namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m x y : Nat} {P : Board}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

private theorem twinPop (two:¬P (4*a+2)) (twin:P (4*a+1) ↔ P (4*a+3)) :
    pop P (4*a+1) (4*a+4)%2=0 := by
  rw [grow _ (by omega),grow _ (by omega),grow _ (by omega),pop0 (by intros;omega),bit0 two]
  by_cases v:P (4*a+1)
  · rw [bit1 v,bit1 (twin.mp v)]
  rw [bit0 v,bit0 (mt twin.mpr v)]

theorem lowEnd (s:Bounds a c k m) (f:Room a c (3*a) P)
    (q:∀ z,z≤a→ (P (3*a+z) ↔ z≠k+3 ∧ z≠k+(m-2) ∧ z≠k+m ∧ z≠a))
    (cap:∀ z,P z→z≤4*a+k+2) (two:¬P (4*a+2)) (twin:P (4*a+1) ↔ P (4*a+3))
    (ev:pop P (4*a+1) (4*a+k+3)%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have q0:P (3*a):=(q 0 (by omega)).mpr (by omega)
    have q1:P (3*a+1):=(q 1 (by omega)).mpr (by omega)
    have q2:P (3*a+2):=(q 2 (by omega)).mpr (by omega)
    have a0:¬P (4*a):=by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega
    have hm:¬P (3*a+k+m):=by rw [Nat.add_assoc,q _ (by omega)];omega
    have holes : Narrow.even a P := by
      unfold Narrow.even
      rw [grow _ (by omega),bit1 (show CrestPass.hole a P a by
          rw [CrestPass.hole,q _ (by omega)];omega),
        Rim.popAdd _ (j:=2) (by omega) (by omega),
        pop0 (by intro z v u;rw [CrestPass.hole,q _ (by omega)];omega),
        CrestPass.countThree (i:=k+3) (j:=k+(m-2)) (x:=k+m)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by intro z v u;rw [CrestPass.hole,q _ (by omega)];omega)]
    have alt (j) (l:2≤j) (u:j≤k+2) (p:P (3*a+j)) :
        Answer a c P (3*a+j) (3*a+1) := by
      let R:=duo a c P (3*a+j) (3*a+1)
      refine ⟨p,⟨q1,by unfold D;omega⟩,Narrow.bare (P:=R) s (kept s.toSize f (by omega) (by omega))
        ⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
        (.inr (iff_of_false (fun v=>a0 v.1.1) (fun v=>hm v.1.1)))
        (Narrow.two (by omega) (by omega) (by omega) (by omega) p q1 (by omega) holes c) ?_⟩
      · intro z r;have :=cap _ r.1.1;have w:=r.2;have v:=r.1.2;unfold D at w v;omega
      exact maxTwo (i:=j) (j:=j) (by
        intro z v w p;apply Classical.byContradiction;intro h
        exact p ⟨⟨(q _ (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
    have high (j) (l:k+4≤j) (u:j<k+m) (p:P (3*a+j)) :
        Answer a c P (3*a+j) (3*a+4) := by
      let R:=duo a c P (3*a+j) (3*a+4)
      have q4:P (3*a+4):=(q _ (by omega)).mpr (by omega)
      have short (z) (r:R z):z≤4*a+3:=by
        have :=cap _ r.1.1;have w:=r.2;unfold D at w;omega
      refine ⟨p,⟨q4,by unfold D;omega⟩,Narrow.xMatch (P:=R) s
        (kept s.toSize f (by omega) (by omega))
        ⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩ ⟨⟨q1,by unfold D;omega⟩,by unfold D;omega⟩
        (iff_of_false (fun v=>a0 v.1.1) (fun v=>hm v.1.1))
        (fun z r=>by have:=short _ r;omega) ?_
        (Narrow.two (by omega) (by omega) (by omega) (by omega) p q4 (by omega) holes c) ?_⟩
      · rw [Rim.popAdd _ (j:=4*a+4) (by omega) (by omega),
          pop0 (l:=4*a+4) (by intro z v _ r;have :=short _ r;omega),Nat.add_zero,
          popEq (Q:=P) (by intro z v w;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
        exact twinPop two twin
      rw [pop0];omega
      intro z v w r
      exact r ⟨⟨(q _ (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases l:x≤3*a
    · exact Narrow.allLow s f q0 q1 ((q _ (by omega)).mpr (by omega)) x l ⟨p,z⟩
    by_cases b:x≤4*a
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
      have :=(q _ (by omega)).mp p
      by_cases z₁:j=1
      · subst j;exact ((alt _ (by omega) (by omega) q2).flip (by unfold D;omega)).reject ⟨p,z⟩
      by_cases v:j≤k+2
      · exact (alt _ (by omega) v p).reject ⟨p,z⟩
      exact (high _ (by omega) (by omega) p).reject ⟨p,z⟩
    have :=cap _ p
    obtain ⟨y,r,u,rp,d,w⟩ : ∃ y,4*a<y ∧ y<4*a+k+3 ∧ P y ∧ x≠y ∧
        ((x=4*a+1 ∧ y=4*a+3) ∨ (x=4*a+3 ∧ y=4*a+1) ∨ 4*a+4≤x ∧ 4*a+4≤y) := by
      by_cases v:x=4*a+1
      · subst x;exact ⟨_,by omega,by omega,twin.mp p,by omega,by omega⟩
      by_cases h:x=4*a+3
      · subst x;exact ⟨_,by omega,by omega,twin.mpr p,by omega,by omega⟩
      have ne:x≠4*a+2:=fun g=>two (g ▸ p)
      have e:=twinPop two twin
      rw [Rim.popAdd _ (j:=4*a+4) (by omega) (by omega)] at ev
      obtain ⟨y,q,u,rp,d⟩:=popOther (by omega:4*a+4≤x) (by omega:x<4*a+k+3) p (by omega)
      exact ⟨y,by omega,u,rp,d.symm,by omega⟩
    obtain ⟨low,pair,drop⟩:=Narrow.upperPair (by omega:4*a<x) (by omega) r (by omega) p rp d c
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    refine (Interval.recursion.mp z).2 ⟨_,⟨rp,by unfold D;omega⟩,ih _ (t ▸ dec) (P:=duo a c P x y)
      (kept s.toSize f (by omega) (by omega))
      (fun i h=>(low _ (by omega)).trans (q _ h))
      (fun _ p=>cap _ p.1.1) (fun p=>two p.1.1)
      ?_ (by have:=drop (4*a+1) (4*a+k+3) (by omega) (by omega) (by omega) (by omega) (by omega);omega) rfl⟩
    rw [pair _ (by omega),pair _ (by omega),twin]
    exact and_congr_right fun _=>by omega
#print axioms lowEnd
end
end Screen.DuoPass.FifthHigh

