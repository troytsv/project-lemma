import NearLineMiddlePassRead
import NearLineMiddlePassA

namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x : Nat} {y : Bool} {P : Board}

def full (a c : Nat) := Front a c (first a c) (4*a-3)
def apex (a : Nat) := 3*a-4
def locked (a c : Nat) (P : Board) :=
  ∀ z, 4*a+(c-2)≤z → z<5*a-4 → P z

theorem fullHigh (s : Size a c) (h : full a c P) : allA a c P ∧ readyB a c P := by
  have := s.offset;have := s.width
  exact ⟨fun t l v=>h.2.1 _ (by omega) v,fun t k=>h.2.1 _ (by omega) (.inr (by omega))⟩

theorem afterHigh (s : Size a c) (h : After a c y P) : allA a c P ∧ readyB a c P := by
  have := s.offset;have := s.width
  refine ⟨fun t l v=>(h.base _ (by omega)).mpr ⟨v,?_⟩,
    fun t k=>(h.base _ (by omega)).mpr ⟨.inr (by omega),?_⟩⟩ <;>
    unfold D move <;> split <;> omega

theorem before (s : Size a c) (h : full a c P ∨ ∃ y, After a c y P)
    (u : x<a) : ¬goodAt a c off P x := by
  rintro ⟨p,v⟩
  apply (recursion.mp v).2
  rcases h with h|⟨y,h⟩
  · exact ⟨_,repliesA s ⟨h.1,by omega,h.2.2⟩ (fullHigh s h).1 (fullHigh s h).2 p u⟩
  exact ⟨_,repliesA s h.stays (afterHigh s h).1 (afterHigh s h).2 p u⟩

/-- The two restoration tests are needed only when the appropriate E
    interval has exactly one hole. -/
def oddRange (a c : Nat) (y : Bool) (x : Nat) :=
  (2*a+(a+1-c)+(if y then 1 else 3) ≤ x ∧ x≤lastOdd a ∧ x%2=1)

structure Prefix (a c : Nat) : Prop where
  near : ∀ P, full a c P →
    (goodAt a c off P (2*a+(a+1-c-3)) ↔ pop P (4*a+(c-2)) (4*a+(a+1-c-3))%2=0)
  cap : ∀ P, full a c P →
    (goodAt a c off P (apex a) ↔ pop P (5*a-3-c) (5*a-4)%2=0)
  raw : ∀ P, full a c P → locked a c P → ∀ x, a≤x → x<4*a-3 →
    x≠move a true → x≠move a false → x≠apex a → ¬goodAt a c off P x
  corner : ∀ y P, After a c y P → ∀ x, oddRange a c y x →
    (goodAt a c off P x ↔ pop P (low a c y) (x+2*a)%2=0)
  puncture : ∀ y P, After a c y P → ∀ z, low a c y≤z → z<5*a-6 →
    pop (cut a c P z) (low a c y) (5*a-6)%2=0 →
      goodAt a c off (cut a c P z) (lastOdd a)
  rest : ∀ y P, After a c y P → ∀ x, a≤x → x<4*a-3 → x≠move a (!y) →
    x≠z a → x≠lastC a → ¬oddRange a c y x → ¬goodAt a c off P x

theorem firstStrip (s : Size a c) (h : top a c P) : locked a c P := by
  have := s.offset;have := s.width
  intro z l u
  apply h.2 z (.inr (by omega))
  rintro ⟨i,v,e⟩
  unfold second hole at v
  omega

theorem frozenStrip (s : Size a c) (p : Prefix a c) (h : top a c P)
    (u : ¬second a c x) :
    ∃ z, z<4*a-3 ∧ goodAt a c off (cut a c P (4*a-3+x)) z := by
  have := s.width; have := s.offset; have := s.even
  have b : full a c P := h.1
  have i : full a c (cut a c P (4*a-3+x)) := b.cutAt (by omega)
  unfold second hole at u
  by_cases y : 4*a-3+x<4*a+(a+1-c-3)
  · refine ⟨_,by omega,(p.near _ i).mpr ?_⟩
    have t : pop P (4*a+(c-2)) (4*a+(a+1-c-3))=4*a+(a+1-c-3)-(4*a+(c-2)) :=
      popfull (fun _ l j=>firstStrip s h _ l (by omega))
    have := dPop (a:=a) (c:=c) (l:=4*a+(c-2)) (r:=4*a+(a+1-c-3)) (x:=4*a-3+x)
      (by omega) (by omega) (by omega) (firstStrip s h _ (by omega) (by omega))
    omega
  refine ⟨_,by unfold apex;omega,(p.cap _ i).mpr ?_⟩
  have t : pop P (5*a-3-c) (5*a-4)=5*a-4-(5*a-3-c) :=
    popfull (fun _ l j=>onStrip s h l j)
  have := dPop (a:=a) (c:=c) (l:=5*a-3-c) (r:=5*a-4) (by omega)
    (by omega) (by omega) (onStrip s h (x:=4*a-3+x) (by omega) (by omega))
  omega

theorem without (s : Size a c) (p : Prefix a c) (h : top a c P) (u : x<4*a-3)
    (l : x≠move a true) (r : x≠move a false) : ¬goodAt a c off P x := by
  have := s.width;have := s.offset;have := s.even
  have b : full a c P := h.1
  by_cases q : x<a
  · exact before s (.inl b) q
  by_cases k : x=apex a
  · rw [k,p.cap P b,popfull (fun _ i j=>onStrip s h i j)]
    omega
  exact p.raw _ b (firstStrip s h) _ (by omega) u l r k

theorem cornerBreak (s : Size a c) (p : Prefix a c) (h : After a c y P)
    (l : low a c y≤x) (u : x<5*a-6) :
    goodAt a c off (cut a c P x) (lastOdd a) := by
  have := s.width;have := s.offset;have := s.even
  apply p.puncture _ _ h _ l u
  have m : pop P (low a c y) (5*a-6) = 5*a-6-low a c y := popfull h.full
  have := dPop (a:=a) (c:=c) (x:=x) (by unfold low move at l;split at l <;> omega) l u (h.full _ l u)
  have t : (5*a-6-low a c y)%2=1 := by unfold low move;split <;> omega
  omega

theorem remaining (s : Size a c) (p : Prefix a c) (h : After a c y P)
    (u : x<4*a-3) (e : x≠move a (!y)) (f : x≠z a) (g : x≠lastC a) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset;have := s.even
  by_cases q : x<a
  · exact before s (.inr ⟨_,h⟩) q
  by_cases v : oddRange a c y x
  · rw [p.corner _ _ h _ v]
    unfold oddRange lastOdd at v
    rw [popfull (fun z l j=>h.full _ l (by omega))]
    have := s.odd
    unfold low move
    cases y <;> simp at * <;> omega
  exact p.rest _ _ h _ (by omega) u e f g v

end
end NearPass
