import NearLineMiddlePassCoreD
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor
theorem packets (s : Size a c) : Spine.Law a c :=
  Spine.packetFamily s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    (Table.prot s) (Table.origin s)

structure Burst (a c t : Nat) (P : Board) extends Frame a c P where
  stock : Spine.Stock a c P
  low : 2≤t
  high : t<c-2
  even : t%2=0
  row : ∀ z, a≤z → z<a+(c-2) → P z
  near : ∀ z, 2*a≤z → z<2*a+t → P z
  count : far a c (cut a c P (a+t))%2=0

theorem Burst.after (s : Size a c) (f : Burst a c t P)
    (w : (x=a+(t-1) ∧ h=t-1) ∨ (x=3*a+(t-1) ∧ h=t)) :
    Spine.Packet a c h (duo a c P (a+t) x) := by
  have := s.width;have := s.offset;have := s.even
  have := f.low;have := f.high;have := f.even
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+t) x
  have g : ∀ z, 2*a+k a c≤z → z<3*a → (Q z ↔ cut a c P (a+t) z) := by
    intro z j u
    exact ⟨And.left,fun y=>⟨y,by have := y.2;unfold D at *;omega⟩⟩
  refine ⟨duoFrame f.toFrame (by omega) (by omega), f.stock.same
    (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (f.row _ (by omega) (by omega))
  · intro i b;rw [duoEq];unfold D
    exact ⟨by omega,fun h=>⟨f.near _ (by omega) (by omega),by omega⟩⟩
  · intro i b p j d u
    have := p.1.2;unfold D at this
    have : j=t ∨ a+j=x := by
      by_cases m : j=t ∨ a+j=x
      · exact m
      exact False.elim (u ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        (f.row _ (by omega) (by omega))))
    omega
  · unfold far;rw [popEq g];exact f.count
  · intro z p;have := p.1.2;have := p.2;unfold D at *;omega
  intro i b p;have := p.1.2;unfold D at this;omega

theorem Burst.pass (s : Size a c) (f : Burst a c t P)
    (e : (P (3*a+(t-1)) ∧ pairs P (3*a) (3*a+t)) ∨ Domino P (3*a) (3*a+(t-1))) :
    ¬goodAt a c off P (a+t) := by
  have := s.width;have := s.offset;have := s.even
  have := f.low;have := f.high;have := f.even
  rcases e with ⟨g,w⟩|d
  · have u := f.after (x:=3*a+(t-1)) (h:=t) s (.inr ⟨rfl,rfl⟩)
    have b : ¬duo a c P (a+t) (3*a+(t-1)) (a+t) := fun p=>p.1.2 (.inl rfl)
    refine refute (y:=3*a+(t-1)) ⟨⟨g,by unfold D;omega⟩,(packets s).second
      (u.two (y:=t) f.low (by omega) f.high f.even f.even b b ?_
       ⟨u.prefixB _ (by omega),u.prefixB _ (by omega)⟩ ?_ ?_ (fun _ => ⟨?_,fun p=>p.2 (.inl rfl)⟩))⟩
    · intro z j l q
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
      rw [Nat.add_assoc];exact iff_of_true (u.prefixB _ (by omega)) (u.prefixB _ (by omega))
    · intro z j l q
      exact iff_of_true ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        (f.row _ (by omega) (by omega))) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        (f.row _ (by omega) (by omega)))
    · exact (w.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) (by
        intro z j l;rw [duoEq];exact and_iff_left (by unfold D;omega))
    have h := w (3*a+(t-2)) (by omega) (by omega) (by omega)
    rw [show 3*a+(t-2)+1=3*a+(t-1) by omega] at h
    exact ⟨⟨h.mpr g,by unfold D;omega⟩,by unfold D;omega⟩
  have u := f.after (x:=a+(t-1)) (h:=t-1) s (.inl ⟨rfl,rfl⟩)
  refine refute (y:=a+(t-1)) ⟨survives (f.row _ (by omega) (by omega)) (by omega) (by omega),
    (packets s).first (u.one (by omega) (by omega) (by omega) ?_ (d.copy (by omega) ?_))⟩
  · intro z j l q
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),
      and_iff_right (f.row _ (by omega) (by omega)),and_iff_right (f.row _ (by omega) (by omega))]
    omega
  intro z j l;rw [duoEq];exact and_iff_left (by unfold D;omega)

#print axioms Burst.pass

end
end NearPass.Fold
