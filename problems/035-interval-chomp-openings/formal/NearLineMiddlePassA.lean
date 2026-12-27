import NearLineMiddlePassNest
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x y b : Nat} {P : Board}

def allA (a c : Nat) (P : Board) := ∀ x, x<a → first a c x → P x
def readyB (a c : Nat) (P : Board) := ∀ x, (a≤x ∧ x<a+c ∨ 2*a+2-c≤x ∧ x<2*a) → P x

theorem countA (s : Size a c) (g : closed a c P) (f : allA a c P) :
    ground a P=a+1-c := by
  have := s.width; have := s.offset
  unfold ground
  rw [Gap.add _ (j:=a+2-2*c) (by omega) (by omega),
    Gap.add _ (l:=a+2-2*c) (j:=a+1-c) (by omega) (by omega),
    popfull (P:=P) (l:=0) (r:=a+2-2*c) (fun z _ u=>f _ (by omega) (.inl u)),
    pop0 (P:=P) (l:=a+2-2*c) (r:=a+1-c) (by
      intro z l u p;have := g.1 _ p; unfold first hole at this;omega),
    popfull (P:=P) (l:=a+1-c) (r:=a) (fun z l u=>f _ u (.inr l))]
  omega

theorem twoA (s : Size a c) (g : closed a c P) (f : allA a c P)
    (p : P x) (u : x<a) (q : P y) (v : y<a) (ne : x≠y)
    (w : b<a) (b0 : first a c b)
    (t : ∀ z, a≤z → ¬D a c x z → ¬D a c y z → z<2*a ∧ D a c b z)
    (e : above a (duo a c P x y)%2=0) : goodAt a c off (cut a c P x) y := by
  have j : cut a c P x y := survives q ne.symm (by omega)
  refine ⟨j,(center w b0 ((g.cutAt (Nat.zero_le x)).cutAt (Nat.zero_le y)) ?_).mpr ⟨?_,e⟩⟩
  · intro z k
    by_cases l : z<a
    · exact .inl l
    exact .inr (t z (by omega) k.1.2 k.2)
  · have := s.even;have := s.odd;have := s.width
    have := countA s g f
    have := ground_one u p c
    have := ground_one v j c
    omega

theorem runCount {l r : Nat} (u : a≤l) (v : l≤r) (w : r≤2*a)
    (h : ∀ z, a≤z → z<2*a → (P z ↔ l≤z ∧ z<r)) :
    above a P=r-l := by
  unfold above
  rw [Gap.add _ u (Nat.le_trans v w),Gap.add _ v w,
    pop0 (P:=P) (l:=a) (r:=l) (by
      intro z i j p;have := (h z i (by omega)).mp p; omega),
    popfull (P:=P) (l:=l) (r:=r) (fun z i j => (h _ (by omega) (by omega)).mpr ⟨i,j⟩),
    pop0 (P:=P) (l:=r) (r:=2*a) (by
      intro z i j p;have := (h z (by omega) j).mp p; omega)]
  omega

def answerA (a c x : Nat) :=
  if a+1-c≤x then c else if x<c-1 ∧ x%2=0 then a+1-c else 0

theorem repliesA (s : Size a c) (g : closed a c P) (f : allA a c P)
    (r : readyB a c P) (p : P x) (u : x<a) :
    goodAt a c off (cut a c P x) (answerA a c x) := by
  have := s.width; have := s.offset; have := s.even
  have e := g.1 _ p
  unfold first hole at e
  unfold answerA
  split
  · refine twoA s g f p u (f _ (by omega) (.inl (by omega))) (by omega) (by omega)
      (b:=0) (by omega) (.inl (by omega)) (by unfold D;intro z l h j;omega) ?_
    rw [runCount (l:=a) (r:=a+c) (by omega) (by omega) (by omega)]
    · omega
    intro z i j
    unfold duo cut D
    exact ⟨by omega,fun k => ⟨⟨r _ (.inl k),by omega⟩,by omega⟩⟩
  split
  · refine twoA s g f p u (f _ (by omega) (.inr (by omega))) (by omega) (by omega)
      (b:=0) (by omega) (.inl (by omega)) (by unfold D;intro z l h j;omega) ?_
    rw [runCount (l:=a) (r:=a+x) (by omega) (by omega) (by omega)]
    · omega
    intro z i j
    unfold duo cut D
    exact ⟨by omega,fun k => ⟨⟨r _ (.inl (by omega)),by omega⟩,by omega⟩⟩
  refine twoA s g f p u (f _ (by omega) (.inl (by omega))) (by omega) (by omega)
    (b:=c-1) (by omega) (.inl (by omega)) (by unfold D;intro z l h j;omega) ?_
  rw [runCount (l:=min (2*a) (2*a+1-c+x)) (r:=2*a) (by omega) (by omega) (by omega)]
  · omega
  intro z i j
  unfold duo cut D
  exact ⟨by omega,fun k => ⟨⟨r _ (.inr (by omega)),by omega⟩,by omega⟩⟩

#print axioms repliesA
end
end NearPass
