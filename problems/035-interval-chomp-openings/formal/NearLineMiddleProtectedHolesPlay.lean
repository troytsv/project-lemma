import NearLineMiddleProtectedHolesLast
namespace NearPass.Band.Holes
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z d w v h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem last (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Shape a c d P) (p : P (3*a-1)) : ¬Loss a c off (cut a c P (2*a-1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.mode
  have eq : k a c=a+1-c := rfl
  have e : pop P (2*a+k a c+3) (3*a-1)%2=1 := by
    have g := u.tail.even (by omega)
    have v : pop P (2*a+k a c+3) (3*a-1+1)%2=0 := by rwa [show 3*a-1+1=3*a by omega]
    rw [pop,ite_eq_left (by omega),bit1 p] at v;omega
  by_cases n : d=0 ∧ P (2*a+k a c+2)
  · have q := u.guard n.1 n.2
    obtain ⟨z,m,h⟩ := setup s u (by decide) (by decide) q
    refine done (survives q (by omega) (by omega)) (Origin.origin s ll hl
      ⟨z,m,.inl ⟨?_,signal s u q⟩⟩)
    unfold duo at h;rw [h,Gap.add _ (j:=2*a+k a c+3) (by omega) (by omega),
      popSingle (r:=2*a+k a c+3) (by omega) (by omega) n.2 (fun _ _ _ _=>by omega)];omega
  obtain ⟨z,m,h⟩ := setup s u (by decide) (by decide) u.b1
  refine done (survives u.b1 (by omega) (by omega)) (Origin.origin s ll hl
    ⟨z,m,.inr ⟨?_,noSignal s u⟩⟩)
  have w : P (2*a+k a c+1) ↔ P (2*a+k a c+2) := by
    by_cases v : d=0
    · exact iff_of_false (u.skip v) (fun q=>n ⟨v,q⟩)
    have := u.head
    rwa [show d=1 by omega] at this
  have v : bit P (2*a+k a c+1)=bit P (2*a+k a c+2) := by unfold bit;rw [propext w]
  unfold duo at h;rw [h,Gap.add _ (j:=2*a+k a c+3) (by omega) (by omega),
    pop,ite_eq_left (by omega),pop,ite_eq_left (by omega),
    pop0 (r:=2*a+k a c+1) (by intro z l h;omega)]
  omega

theorem play (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Shape a c d P) : Loss a c off P := by
  have := s.width;have := s.offset
  have hh := hallLaw s ll hl
  have pl := protectedLaw s ll hl hh
  refine Anchor.solve (Shape a c d) (fun Q h=>⟨fun _ p=>by have := h.bound _ p;omega,
    h.free s ll hl,?_⟩) u
  intro x l q
  by_cases high : 2*a+2≤x
  · exact pairC s h high q
  by_cases z : x=2*a
  · subst x;exact .inl (zero s hh h)
  have n : x≠2*a+1 := fun e=>h.c1 (e ▸ q)
  by_cases r : x=2*a-1 ∧ Q (3*a-1)
  · obtain ⟨rfl,p⟩:=r;exact .inl (last s ll hl h p)
  by_cases v : 2*a-2≤x
  · exact .inl (endReply s (twoRowsLaw s ll hl) h (by by_cases w : x=2*a-1;exact .inr ⟨w,fun t=>r ⟨w,t⟩⟩;omega))
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  by_cases t : i<c-2
  · exact lowB s ll h t q
  exact .inl (center s pl h (by omega) (by omega))

#print axioms last
#print axioms play
end
end NearPass.Band.Holes
