import ZeroPassHReply
namespace Screen.DuoPass.FifthHigh.ZeroRead.Spur
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Station.first (s : Bounds a c k m) (p : Station a c k m i P)
    (o : i%2=1) : Answer a c P (3*a+3) (4*a+1) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset
  have g:=p.base 3 (by omega)
  let R:=duo a c P (3*a+3) (4*a+1)
  refine ⟨g,⟨p.tip.mpr o,by unfold D;omega⟩,
    Narrow.bareAny (P:=R) s (holdDuo s p.f (by omega) (by omega))
      ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
      (.inl ⟨⟨p.q1 s,by unfold D;omega⟩,by unfold D;omega⟩) ?_
      ⟨k,by omega,by omega,⟨p.base _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩
  · intro z w;apply Nat.le_of_not_gt;intro h
    have :=p.cap _ w.1.1 (by omega);have r:=w.1.2;have b:=w.2;unfold D at r b;omega
  change hs a R%2=0
  unfold R duo;rw [extra (by omega)]
  have h:=p.e;unfold hs at h ⊢
  rw [←Narrow.toggle (by omega) (by omega) g c];omega

theorem Station.loss (s : Bounds a c k m) (p : Station a c k m i P) :
    Loss a c off P := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  by_cases v : i%2=0
  · exact evenH s p v
  have o : i%2=1:=by omega
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,g,w⟩
    by_cases v : 4*a≤x
    · rcases p.cap _ g v with h|⟨h,z⟩
      · subst x;exact ((p.first s o).flip (by unfold D;omega)).reject ⟨g,w⟩
      obtain ⟨y,b,r⟩:=p.later s g h
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) g
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact (Interval.recursion.mp w).2 ⟨y,b,ih _ (n ▸ dec) r rfl⟩
    by_cases l : x≤3*a
    · exact lowH s p l ⟨g,w⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases q : j=1
    · subst j;exact (p.one s o).reject ⟨g,w⟩
    by_cases z : j=3
    · subst j;exact (p.first s o).reject ⟨g,w⟩
    by_cases r : k+i<j ∧ (j-k)%2=0
    · obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤j)
      exact (p.highEven s o (by omega : i<u) (by omega) (by omega)).reject ⟨g,w⟩
    exact (p.three s o (by omega) (by omega) z g (by omega)).reject ⟨g,w⟩

#print axioms Station.loss

end
end Screen.DuoPass.FifthHigh.ZeroRead.Spur
