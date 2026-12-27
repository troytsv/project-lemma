import GapPassWindPairs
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

theorem State.loss (s:Bounds a c k n) (p:State a c k n h r P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction b:count P (5*a) using Nat.strongRecOn generalizing P r with
  | ind t ih =>
    have :=p.idx
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,u,d⟩
    have back (y r') (py:cut a c P x y) (v:State a c k n h r' (duo a c P x y)):False:=by
      have l : x<5*a:=by
        by_cases j:4*a≤x
        · have :=p.cap _ u j;omega
        omega
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) u
        (fun p=>p.1.2 (.inl rfl)) (5*a) l
      exact (Interval.recursion.mp d).2 ⟨y,py,ih _ (b ▸ dec) v rfl⟩
    by_cases l:4*a≤x
    · obtain ⟨y,m,v⟩:=State.cutY s p l u
      exact back y r m v
    by_cases f:∃ z,P z ∧ 4*a≤z ∧ ¬D a c x z
    case neg =>
      exact State.inherit s p u (fun z t v=>Classical.byContradiction fun q=>f ⟨z,t,v,q⟩) ⟨u,d⟩
    obtain ⟨z,w,m,e⟩:=f
    have g:=State.large s p w m
    have bound:=p.cap _ w m
    unfold D at e
    by_cases a0:x<3*a
    · have upper:=(p.row _ (by omega) a0).mp u
      by_cases j:x<2*a+k+r
      · exact (Interval.recursion.mp d).2 ⟨_,State.first s p (by omega) j⟩
      have eq:x=2*a+k+r:=by omega
      subst x
      by_cases hi:r=h
      · exact (State.edge s p g hi).reject ⟨u,d⟩
      have v:=State.peel s p g (by omega)
      exact back _ _ v.1 v.2
    by_cases j:x=3*a
    · subst x;exact (State.d2 s p g).reject ⟨u,d⟩
    by_cases j:x≤3*a+k
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
      have ne:=(p.low i (by omega)).mp u
      exact (State.lower s p g (by omega) ne.2 (by omega)).reject ⟨u,d⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a+k≤x by omega)
    by_cases v:i≤h
    · exact (State.higher s p g (by omega) ((p.high i (by omega) v).mp u)).reject ⟨u,d⟩
    have hr:i≤r:=Nat.le_of_not_gt (fun q=>p.upper i q (by omega) u)
    obtain ⟨y,b,w⟩:=State.cutH s p g (by omega) hr u
    exact back y r b w

#print axioms State.loss
end Wind
end
end Screen.Coast.GapPass
