import Family
namespace Rim
open Interval
noncomputable section
variable {a c x y : Nat} {P : Board} {J : Mark}

theorem coverCut (h : D a c y x) : duo a c P x y = cut a c P y := by
  funext z; apply propext
  rw [duo_eq]
  exact and_congr_right fun _ => ⟨fun n g => n (.inr g),
    fun n v => v.elim (fun j => n (D.trans h j)) n⟩

theorem dominates (r : 0<a) (h : D a c y x) (l : y<x)
    (w : goodAt a c J P y) : ¬goodAt a c J P x := by
  intro u
  have p : cut a c P x y := survives w.1 (by omega) (by omega)
  have z := (recursion.mp u.2).2
  exact z ⟨y,p,show Loss a c J (duo a c P x y) by rw [coverCut h]; exact w.2⟩

theorem firstFloor (s : Size a c) : Floor a c (initial a c) := by
  have := s.offset; have := s.width
  constructor
  · intro x v; unfold pin at v; unfold initial hole; omega
  intro x v _ y l r
  unfold zed at v; unfold initial hole; omega

theorem firstN (s : Size a c) : N c (initial a c)%2=0 := by
  have := s.offset; have := s.width; have := s.even
  unfold N
  rw [popfull (by intro z l r; unfold initial hole; omega)]; omega

theorem firstSafe (s : Size a c) : ¬mark a c (initial a c) := by
  have f := firstFloor s
  have n := firstN s
  have t := f.sum
  rintro (w|⟨m,_⟩)
  · exact w (f.quiet s)
  omega

theorem firstEven (s : Size a c) (l : 3≤x) (r : x≤c) (e : x%2=0) :
    mark a c (cut a c (initial a c) x) := by
  have := s.offset; have := s.width
  have p : initial a c x := .inl (by omega)
  have v := (firstFloor s).sum
  have n := firstN s
  have q := nStep s l (by omega) p
  right
  rw [sameFlag s (by omega)]
  refine ⟨by omega,?_⟩
  have w : pop (cut a c (initial a c) x) (a+x) (a+c+1)=0 := by
    apply pop0; intro z i j u; apply u.2; unfold D; omega
  have d : pop (cut a c (initial a c) x) (a+2) (a+x)=a+x-(a+2) := by
    apply popfull; intro z i j
    exact survives (.inr (by omega)) (by omega) (by omega)
  unfold Z
  rw [popAdd _ (show a+2≤a+x by omega) (show a+x≤a+c+1 by omega),d,w]; omega

theorem firstLow (s : Size a c) (l : x≤2) (p : initial a c x) :
    mark a c (cut a c (initial a c) x) := by
  have v := (firstFloor s).sum
  have q := firstN s
  have := s.width; have := s.offset
  right
  rw [zClear s l,bits (by omega),bits (by omega),bits (by omega),
    show N c (cut a c (initial a c) x)=N c (initial a c) from cPop (by omega) (by omega)]
  have b := bit1 p
  have w : x=0 ∨ x=1 ∨ x=2 := by omega
  rcases w with rfl|rfl|rfl <;> simp <;> omega

def exceptional (a c x : Nat) :=
  low a c x ∨ (a≤x ∧ x≤a+2) ∨ (2*a≤x ∧ x≤2*a+2)

theorem candidates (s : Size a c) (w : goodAt a c (mark a c) (initial a c) x) :
    Start a c x ∨ exceptional a c x := by
  have := s.width; have := s.offset; have := s.even
  have safe := (recursion.mp w.2).1
  have h := w.1
  by_cases l : x≤2
  · exact False.elim (safe (firstLow s l h))
  by_cases v : x≤c
  · by_cases ev : x%2=0
    · exact False.elim (safe (firstEven s (by omega) v ev))
    exact .inl ⟨s,by omega,by omega,by omega⟩
  right
  by_cases b : a-3≤x ∧ x<a
  · have p : initial a c (a+2) := .inr (by omega)
    exact False.elim (safe (.inl (pinQ s (firstFloor s) b.1 b.2 (.inl (bit1 p)))))
  have first := family (a:=a) (c:=c) (t:=3) ⟨s,by omega,by omega,by decide⟩
  have last := family (a:=a) (c:=c) (t:=c-1) ⟨s,by omega,by omega,by omega⟩
  have m : ¬D a c 3 x := fun d => dominates (by omega) d (by omega) first w
  have k : ¬D a c (c-1) x := fun d => dominates (by omega) d (by omega) last w
  unfold D at m k; unfold initial hole at h
  unfold exceptional low
  omega

#print axioms candidates
end
end Rim
