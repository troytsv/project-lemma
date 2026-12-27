import EightJetEndTwins
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

theorem proof (lo:31≤a) (s:Slice K n 0 n) (b:Frame a P m) (key:Known K n m) :
    Loss a 8 (trigger a) P := by
  induction z:Interval.count P (2*a+5) using Nat.strongRecOn generalizing P m with
  | ind z ih=>
    obtain ⟨dark,legal,all⟩:=stamp s key
    refine recursion.mpr ⟨(mt (b.data.signal lo).mp dark),?_⟩
    rintro ⟨x,t,w⟩
    have v:=b.cap _ t
    obtain ⟨i,h,p⟩:=slot lo v.1 v.2
    have next : ∀ {j}, Known K n j → (∃y,cut a 8 P x y ∧ Frame a (duo a 8 P x y) j) → False:=by
      rintro j k ⟨y,u,r⟩
      have d:=size_down (Q:=duo a 8 P x y) (fun _ q=>q.1.1) t (fun q=>q.1.2 (.inl rfl)) (2*a+5) v.2
      exact (recursion.mp w).2 ⟨_,u,ih _ (z ▸ d) r k rfl⟩
    by_cases e:m.testBit i
    · rcases all i h e with exit|⟨j,r,o,l,k,known⟩
      · exact (recursion.mp w).1 (((b.data.after lo h p).signal lo).mpr exit)
      apply next known
      by_cases q:ready m i
      · have a1:=b.step lo h p t e q
        obtain ⟨y,d,f⟩:=a1.select l k
        exact ⟨y,d,a1.step lo l f d k o⟩
      have d:i=26:=by
        by_cases u:i=26
        · exact u
        exact (q (by simp [ready,u])).elim
      subst i
      have j25:=r.resolve_left q
      subst j
      exact b.reverse lo p t e k
    exact next key (b.same lo h legal p t e)
#print axioms proof

end
end Interval.Eight.Jet.End
