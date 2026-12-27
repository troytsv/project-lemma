import NearLineFansNose
import NearLineMiddlePassBurstOdd
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Band Fold Anchor
namespace Line

theorem veryLow (f : Line a c n P) (s : Size a c) (j : t<c-2)
    (u : t=0 ∨ t%2=1) : ¬goodAt a c off P (a+t) := by
  have := s.width;have := s.offset;have := s.even
  apply stop (y:=c-2)
  apply Wing.lowAttack s f.toFrame (f.bc s _ (by omega) (by omega))
    (f.row _ (by omega) (by omega)) _ j (f.row _ (by omega) (by omega))
  · rcases u with n|n
    · exact .inr ⟨n,1,by omega,by omega,f.row _ (by omega) (by omega),rfl,by intro x l u;omega⟩
    left;unfold T;rw [popfull (fun _ l r=>f.before s l (by omega))];omega
  unfold U;rw [popfull (fun _ l r=>f.row _ l (by omega))];omega

theorem tiny (f : Line a c n P) (s : Size a c)
    (l : 2≤t) (u : t<c-2) (e : t%2=0)
    (d : (P (3*a+(t-1)) ∧ pairs P (3*a) (3*a+t)) ∨ Domino P (3*a) (3*a+(t-1))) :
    ¬goodAt a c off P (a+t) := by
  have := s.width;have := s.offset;have h : t≤k a c := by unfold k;omega
  have m : ∀ z, 2*a≤z → z<2*a+t → P z := fun _ j r=>f.before s j (by omega)
  by_cases o : far a c (cut a c P (a+t))%2=0
  · exact Burst.pass s ⟨f.toFrame,.inl (fun _ _ _=>f.row _ (by omega) (by omega)),
      l,u,e,fun _ j r=>f.row _ j (by omega),m,o⟩ d
  exact oddTail s f.toFrame f.row (m _ (by omega) (by omega)) (m _ (by omega) (by omega)) l h
    (by rw [tally s h m];omega)


theorem smallB (h : Line a c n P) (s : Size a c) (l : t<c-2) :
    ¬goodAt a c off P (a+t) := by
  have :=s.width;have :=s.offset;have :=s.even
  by_cases v:t=0 ∨ t%2=1
  · exact h.veryLow s l v
  have b : ∀ z,3*a<z → z<3*a+t → P z := fun z d r=>h.fourth _ d (by omega) (by omega) (by omega)
  apply h.tiny s (by omega) l (by omega)
  by_cases e:P (3*a)
  · left
    have all : ∀ z,3*a≤z → z<3*a+t → P z := by
      intro z l u
      by_cases f:z=3*a
      · exact f.symm ▸ e
      exact b z (by omega) u
    exact ⟨all _ (by omega) (by omega),fun _ d r e=>iff_of_true (all _ d r) (all _ (by omega) (by omega))⟩
  exact .inr ⟨3*a,by omega,by omega,rfl,by intro z l u;omega,e,
    fun _ d r e=>iff_of_true (b _ (by omega) (by omega)) (b _ (by omega) (by omega))⟩

theorem centralB (h : Line a c n P) (s : Size a c) (g : Common a c)
    (l : c-2≤t) (r : t<2*c-3) :
    ¬goodAt a c off P (a+t) := by
  have :=s.width;have :=s.offset;have :=s.even
  by_cases q:t%2=1 ∨ t=c-2 ∧ P (3*a-1)
  · apply oddTail s h.toFrame h.row (h.before s (by omega) (by omega)) (h.before s (by omega) (by omega))
      (by omega) (by unfold k;omega)
    rw [tally s (by unfold k;omega) (fun _ d u=>h.before s d (by omega))]
    unfold far k
    rcases q with e|⟨v,w⟩
    · rw [pop0 (by intro z l u p;have :=p.2;unfold D at this;omega)];omega
    have z : cut a c P (a+t) (3*a-1) := ⟨w,by unfold D;omega⟩
    rw [popSingle (by omega) (by omega) z (by intro x j t p;have :=p.2;unfold D at this;omega)]
    omega
  have gd : t=c-2 → ¬P (3*a-1) ∧ ¬P (3*a) := by
    intro o
    have no:¬P (3*a-1):=fun b=>q (.inr ⟨o,b⟩)
    have :=mt (h.last s).2.2.1.mpr no
    exact ⟨no,mt (h.last s).2.2.2.mp (by omega)⟩
  exact stop (h.middle s g.mid (t:=max 1 (t-(c-1))) l r (by omega) gd (by omega) (by omega) (by omega)).1

theorem bRow (h : Line a c n P) (s : Size a c) (g : Common a c)
    (l : a≤x) (u : x<2*a) : ¬goodAt a c off P x := by
  have :=s.width;have :=s.offset
  by_cases v:x=2*a-1
  · subst x;exact h.finalB s g
  by_cases w:x=2*a-2
  · subst x;exact stop (penultimate s h.field h.base (h.bc s))
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le l
  by_cases e:t<c-2
  · exact h.smallB s e
  by_cases r:t<2*c-3
  · exact h.centralB s g (by omega) r
  exact h.high s g.pt (by omega) (by omega)

end Line

end
end NearPass.Fans
