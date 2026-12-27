import GapPassFrontTouch
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

open CrestPass

open Narrow
namespace Solo


theorem Single.one (s : Bounds a c k n) (h : Single a c k n i t P)
    (gap : ∃ j, 4≤j ∧ j≤n ∧ ¬P (3*a+j)) : ¬goodAt a c off P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  by_cases e : P (4*a) ↔ P (3*a+k+n)
  · exact (h.lowReply s (by omega) (by omega) (h.q s 1 (by omega)) (.inr e)).reject
  have b : n≤t := Nat.le_of_not_gt fun g=>e (h.same g)
  have m :=h.mid s (k+n) (by omega) (by omega)
  have z : ¬P (4*a) := fun y=>e (iff_of_true y (by rw [Nat.add_assoc];exact m))
  have w : t=n := by
    by_cases v:t=n
    · exact v
    exact False.elim (z (by rw [show 4*a=3*a+a by omega];exact h.mid s _ (by omega) (by omega)))
  subst t
  rintro ⟨p,d⟩
  let W:=cut a c P (3*a+1)
  have v : W (4*a+k+n) := ⟨h.high,by unfold D;omega⟩
  have top (y) (b:W y) (l:4*a<y) : y=4*a+k+n := by
    have :=h.cap y b.1;have :=b.2;unfold D at this;omega
  obtain ⟨j,l,u,j'⟩:=gap
  refine Screen.DuoPass.FifthHigh.bend s
    ⟨h.f.toReady.keep s.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
    ⟨h.q s 0 (by omega),by unfold D;omega⟩ (fun b=>b.2 (.inl rfl))
    ⟨h.q s 2 (by omega),by unfold D;omega⟩ ⟨h.q s 3 (by omega),by unfold D;omega⟩
    (fun i l u=>⟨h.mid s _ (by omega) (by omega),by unfold D;omega⟩) (fun b=>z b.1)
    v (fun y b l=>by have :=top y b l;omega) ?_ ?_ ⟨j,l,u,fun b=>j' b.1⟩ d
  · change pop (CrestPass.hole a _) _ _ %2=0
    rw [←toggle (by omega) (by omega) p c]
    have :=h.hs;omega
  change pop W _ _ %2=1
  rw [popSingle (by omega) (by omega) v (by intro z l u b;exact top _ b (by omega))]

theorem Single.loss (s : Bounds a c k n) (h : Single a c k n i t P)
    (gap : ∃ j, 4≤j ∧ j≤n ∧ ¬P (3*a+j)) : Loss a c off P := by
  induction e : count P (5*a+1) using Nat.strongRecOn generalizing P with
  | ind b ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,w⟩
    by_cases d : x≤3*a
    · exact allLow s h.f (h.q s 0 (by omega)) (h.q s 1 (by omega))
        (h.mid s _ (by omega) (by omega)) x d ⟨p,w⟩
    by_cases z : x=3*a+1
    · subst x;exact h.one s gap ⟨p,w⟩
    by_cases l : x≤3*a+i
    · exact (h.lowReply s (by omega) l p (.inl z)).reject ⟨p,w⟩
    by_cases m : 3*a+t≤x ∧ x≤3*a+k+t
    · exact (h.cross s m.1 m.2 p (by omega) (by omega) h.low).reject ⟨p,w⟩
    rcases h.cap _ p with m'|m'|m'
    · obtain ⟨y,q,v⟩:=h.step s p (by omega) m' (by omega)
      have g := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a+1) (by omega)
      obtain ⟨j,l,u,r⟩:=gap
      exact (recursion.mp w).2 ⟨y,q,ih _ (e ▸ g) v ⟨j,l,u,fun b=>r b.1.1⟩ rfl⟩
    · exact ((h.cross s (by omega) (by omega) (h.mid s t (by omega) (by omega)) m'.1 m'.2 p).flip
        (by unfold D;omega)).reject ⟨p,w⟩
    subst x
    exact ((h.lowReply s (by omega) (by omega) (h.q s 2 (by omega)) (.inl (by omega))).flip
      (by unfold D;omega)).reject ⟨p,w⟩

#print axioms Single.loss
end Solo
end
end Screen.Coast.GapPass
