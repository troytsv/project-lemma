import NearLineMiddlePassDoubleC
import NearLineMiddleSwitchHinge
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Double.tail1 (s : Size a c) (f : Double a c i 1 r P)
    (x : ¬P (3*a-1)) (o : r%2=0) :
    Quiet a c P (2*a+(r+1)) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even;have := f.high
  have := f.hi;have := f.odd
  have d : pairs P (3*a) (3*a+r) := by
    intro z j h v;rw [f.mask _ j (by omega),f.mask _ (by omega) (by omega)];omega
  have g : ¬P (3*a+r) := fun p=>by have := (f.mask _ (by omega) (by omega)).mp p;omega
  by_cases t : i=a-4
  · subst i;exact hingeEnd s f.toCore (Switch.guarded s) f.blank (iff_of_false f.noneY x)
      (by omega) (by omega) (by omega) g d
  by_cases h : r=c-4
  · subst r;rw [show c-4+1=c-3 by omega]
    exact refute (f.extended s (pen s) (by omega) f.roof f.blank (iff_of_false f.noneY x) d g)
  exact refute (f.pen s (pen s) (by omega) (by omega) f.blank (by omega))

theorem Double.near (s : Size a c) (sl : SpurLaw a c) (f : Double a c i l r P)
    (x : ¬P (3*a-1)) (u : t<c-2) :
    Quiet a c P (2*a+t) := by
  have := s.width;have := s.offset;have := s.even;have := f.low;have := f.sep
  by_cases v : t%2=0 ∨ P (3*a+(t-1))
  · exact f.shallow s u v
  have o : t%2≠0 := fun h=>v (.inl h)
  by_cases q : t=1
  · subst t
    by_cases h : i=a-4
    · subst i
      exact hingeEnd s f.toCore (Switch.guarded s) f.blank (iff_of_false f.noneY x)
        (by omega) u rfl f.origin (by intro z j h;omega)
    exact refute (f.pen s (pen s) (by omega : 1<c-3) rfl f.blank (by omega))
  have y : t=l+1 ∨ t=r+1 := by
    have := mt (f.mask (3*a+(t-1)) (by omega) (by omega)).mpr (fun p=>v (.inr p));omega
  rcases y with rfl|rfl
  · by_cases h : l=c-4
    · subst l;rw [show c-4+1=c-3 by omega];exact f.entry s
    by_cases n : i=a-4 ∧ l≤c-8
    · have e := n.1;subst i;exact f.spur s sl x (by omega) n.2
    exact refute (f.pen s (pen s) (by omega) (by omega) f.blank (by unfold k;omega))
  by_cases j : l=1
  · subst l;exact f.tail1 s x (by omega)
  exact f.inner s (Switch.guarded s) (by omega) (by omega)

theorem Double.neutral (s : Size a c) (f : Double a c i l r P)
    (x : ¬P (3*a-1)) (h : t<c-2) (p : P (3*a+t)) :
    pair a c P (a+(c-2)) (3*a+t) := by
  have := s.width;have := s.offset;have := s.even
  apply f.stepD s (by omega) (by omega) (by omega) (fun _=>x)
    (by omega) h p
  refine .inl ⟨h,?_,.inl rfl⟩
  have := f.lowParity s (x:=1) (by omega) f.low
  unfold LowParity
  rw [show 3*a+(c-2-(c-1))=3*a by omega,Gap.add _ (j:=3*a+1) (by omega) (by omega),
    pop0 (l:=3*a) (by intro z j h p;exact f.origin ((show z=3*a by omega) ▸ p))]
  omega

theorem doubled (s : Size a c) (sl : SpurLaw a c) (be : DoubleEarly a c)
    (se : StripEarly a c) : DoubleLaw a c := by
  have := s.width;have := s.offset
  intro i l r P f ns x
  have := f.low;have := f.sep;have := f.high;have := f.hi
  have q : ∃ d, d<c-2 ∧ P (3*a+d) := by
    have e : ∃ d, 1≤d ∧ d≤3 ∧ d≠l ∧ d≠r := by
      by_cases j : l=1
      · by_cases k : r=2
        · exact ⟨3,by omega⟩
        exact ⟨2,by omega⟩
      exact ⟨1,by omega⟩
    obtain ⟨y,d⟩:=e;exact ⟨y,by omega,(f.mask _ (by omega) (by omega)).mpr (by omega)⟩
  obtain ⟨v,t,p⟩:=q
  apply recursion.mpr; refine ⟨id,?_⟩
  rintro ⟨z,w⟩
  by_cases j : z<2*a
  · exact f.noB s (fun _ l h n=>be f ns l h n) (fun _=>refute (f.neutral s x t p).1)
      (fun _ l h n=>f.stripB s ns se l h n) (lastAny s f.toCore f.roof
        (fun p=>False.elim (f.blank p))) j w
  by_cases b : z<3*a
  · have y : z<3*a-3 := by
      have : z≠3*a-3 := fun h=>f.blank (h ▸ w.1)
      have : z≠3*a-2 := fun h=>f.noneY (h ▸ w.1)
      have : z≠3*a-1 := fun h=>x (h ▸ w.1)
      omega
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt j)
    have := (f.fullC _ (by omega) y).mp w.1
    by_cases h : d<c-2
    · exact f.near s sl x h w
    obtain ⟨_,g⟩:=f.cReply s (by omega : c-2≤d) (by omega) (by omega)
    exact refute g.2 w
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  by_cases h : d<c-2
  · exact refute (f.neutral s x h w.1).2 w
  by_cases g : d=c-2
  · subst d;exact f.pin w.1
  have := f.noD s w.1 (by omega) (f.roof _ w.1)
  have : i=a-4 → 3*a+d≠4*a-5 := fun h e=>f.tip h (e ▸ w.1)
  obtain ⟨_,m⟩:=f.dReply s (by omega : c-1≤d) (by omega) (by omega)
  exact refute m.2 w

#print axioms doubled

end
end NearPass.Index
