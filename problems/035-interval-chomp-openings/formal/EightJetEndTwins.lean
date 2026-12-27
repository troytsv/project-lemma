import EightJetEndStep
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

theorem Frame.same (b:Frame a P m) (lo:31≤a) (h:i<40)
    (s:m.testBit 26 ∨ (¬m.testBit 40 ∧ m%2^39<2^27))
    (p:Pick a i x) (t:P x) (r:¬m.testBit i) :
    ∃ y,cut a 8 P x y ∧ Frame a (duo a 8 P x y) m := by
  have g:=geometry2 lo h p
  by_cases e:i=26
  · subst i
    have b0:=s.resolve_left r
    have h0:=b.small b0.1
    have l:band a P%2=0:=by have:=mt b.center.mpr r;omega
    obtain ⟨y,j,k,u,f⟩:=popOther (by omega:12≤x) (by omega:x<a-12) t l
    have v:cut a 8 P x y:=⟨u,by unfold D;omega⟩
    have z:Pick a 26 y:=⟨j,k⟩
    refine ⟨_,v,fun _ q=>b.cap _ q.1.1,?_,?_,?_,fun _=>massZero (massZero h0 _) _⟩
    · intro d w m1
      rw [b.data _ w m1,duo,cut,cut]
      by_cases n:d<27
      · rw [and_iff_left (show ¬D a 8 x (pos a d) by unfold pos D;repeat' first|omega|split),and_iff_left (by unfold pos D;repeat' first|omega|split)]
      have u:¬P (pos a d):=by
        have F:=Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0.2 (Nat.pow_le_pow_right (by decide) (by omega:27≤d)))
        rw [Nat.testBit_mod_two_pow,decide_eq_true w,Bool.true_and] at F
        rw [←b.data _ w m1,F];decide
      simp [u]
    · have a0:=bandDrop lo h p t
      have a1:=bandDrop lo h z v
      rw [ite_eq_left rfl] at a0 a1
      rw [duo,b.center];omega
    rw [duo,massZero (massZero h0 _) _,b.stock,h0]
  by_cases d:i=39
  · subst i
    have l:mass a P%2=0:=by have:=mt b.stock.mpr r;omega
    obtain ⟨y,j,k,u,f⟩:=popOther (by omega:a+11≤x) (by omega:x<2*a-7) t l
    have v:cut a 8 P x y:=⟨u,by unfold D;omega⟩
    have z:Pick a 39 y:=by unfold Pick;simp [j,k]
    have h0:=massDrop lo h p t e
    have h1:=massDrop lo h z v e
    simp at h0 h1
    refine ⟨_,v,fun _ q=>b.cap _ q.1.1,?_,?_,?_,?_⟩
    · intro d w m1
      rw [b.data _ w m1,duo,cut,cut]
      rw [and_iff_left (show ¬D a 8 x (pos a d) by unfold pos D;repeat' first|omega|split),and_iff_left (by unfold pos D;repeat' first|omega|split)]
    · have a0:=bandDrop lo h p t
      have a1:=bandDrop lo h z v
      rw [ite_eq_right e] at a0 a1
      rw [duo,b.center];omega
    · rw [duo,b.stock];omega
    intro n
    exact massZero (massZero (b.small n) _) _
  rw [Pick,ite_eq_right e,ite_eq_right d] at p
  exact (r ((b.data i (by omega) e).mpr (p ▸ t))).elim

theorem Frame.reverse (b:Frame a P m) (lo:31≤a) (p:Pick a 26 x) (t:P x)
    (q:m.testBit 26) (r:(move m 26).testBit 25) :
    ∃ y,cut a 8 P x y ∧ Frame a (duo a 8 P x y) (move (move m 26) 25) := by
  have n:Pick a 25 11:=by rfl
  have h:=geometry2 lo (by decide) p
  have l:=(takeBit _ _ _).mp r |>.1
  have w:P 11:=by exact (b.data 25 (by decide) (by decide)).mp l
  have u:=b.step lo (by decide) n w l (by simp [ready])
  have z:=u.step lo (by decide) p (show cut a 8 P 11 x from ⟨t,by unfold D;omega⟩)
    ((takeBit _ _ _).mpr ⟨q,by decide⟩) (by simp [ready,move,Nat.testBit_and,show (keep 25).testBit 40=false by decide])
  have v:duo a 8 P x 11=duo a 8 P 11 x:=by
    funext d;apply propext;unfold duo cut;exact and_right_comm
  refine ⟨11,⟨w,by unfold D;omega⟩,?_⟩
  rw [v,move,move,Nat.and_assoc,Nat.and_comm (keep 26),←Nat.and_assoc]
  exact z

end
end Interval.Eight.Jet.End
