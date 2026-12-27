import NearLineMiddleAnchorExtStock
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem missingCount (b : l≤i) (u : i<r) (w : ∀ z, l≤z → z<r → (P z ↔ z≠i)) :
    pop P l r +1 = r-l := by
  have n := popDrop (P:=fun _ => True) (Q:=P) b u trivial
    (fun z j v => (w z j v).trans (and_iff_right trivial).symm)
  rw [popfull (fun _ _ _ => trivial)] at n; exact n

structure Pierce (a c h l z : Nat) (P : Board) extends Frame a c P where
  range : 3≤h
  top : h≤c-3
  odd : h%2=1
  lo : 0<l
  hi : l<h
  key : l=1 ∧ z=a+k a c+2 ∨ 1<l ∧ z=a+2*(c-1)
  front : ∀ i, i<h → P (a+i)
  shifted : pairs P (a+1) (a+(c-3))
  beforeB : ∃ Q, Stock a c Q ∧ ∀ t, a+(c-3)≤t → t<2*a → (P t ↔ Q t ∧ t≠z)
  row : ∀ t, 2*a≤t → (P t ↔ t<2*a+h ∧ t≠2*a+l)

theorem Pierce.high (s : Size a c) (f : Pierce a c h l z P)
    (t : Nat) (b : a+2*(c-1)≤t) (u : t<2*a) : P t ↔ t≠z := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨Q,m,d⟩ := f.beforeB
  exact (d t (by omega) u).trans (and_iff_right (m.high s b u))

theorem Pierce.edge (s : Size a c) (f : Pierce a c h l z P) : P (a+(c-3)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  obtain ⟨Q,m,d⟩ := f.beforeB
  exact (d _ (by omega) (by omega)).mpr ⟨m.edge s,by omega⟩

theorem Pierce.pen (s : Size a c) (f : Pierce a c h l z P) : P (2*a-2) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  exact (f.high s _ (by omega) (by omega)).mpr (by omega)

theorem Pierce.last (s : Size a c) (f : Pierce a c h l z P) : P (2*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  exact (f.high s _ (by omega) (by omega)).mpr (by omega)

theorem Pierce.low (s : Size a c) (f : Pierce a c h l z P) :
    U a P (c-3)%2=1 ∧ U a P (c-2)%2=0 ∧ above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  have n := oddFrom (j:=a+(c-3)) (f.front 0 (by omega)) (by omega) f.shifted (by omega)
  rw [Nat.add_zero] at n
  obtain ⟨Q,m,d⟩ := f.beforeB
  have e := popDrop (by omega) (by omega) (m.high s (z:=z) (by omega) (by omega)) d
  have := m.even s
  refine ⟨n,?_,?_⟩
  · unfold U; rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega),
      popfull (l:=a+(c-3)) (by intro i j v; rw [show i=a+(c-3) by omega]; exact f.edge s)]
    omega
  unfold above
  rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega)]; omega

theorem Pierce.count (s : Size a c) (f : Pierce a c h l z P) (u : h≤i) : T a P i+1=h := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  have n : pop P (2*a) (2*a+h)+1=2*a+h-2*a :=
    missingCount (i:=2*a+l) (by omega) (by omega) (by
      intro y b e; rw [f.row _ b]; exact and_iff_right e)
  unfold T
  rw [Gap.add _ (j:=2*a+h) (by omega) (by omega),
    pop0 (l:=2*a+h) (by intro y b e p; have := (f.row _ (by omega)).mp p; omega)]
  omega

theorem Pierce.bound (s : Size a c) (f : Pierce a c h l z P) :
    ∀ i, P i → i<2*a+(c-2) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  intro i p
  by_cases u : i<2*a
  · omega
  have := (f.row _ (by omega)).mp p; omega

theorem Pierce.h2 (s : Size a c) (f : Pierce a c h l z P) (w : l=1) :
    H a c P 2 +1 = c-3 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  have e : H a c P 2 +1=2*a-(a+k a c+2) :=
    missingCount (i:=z) (by omega) (by omega) (fun i j r => f.high s i (by omega) r)
  omega

theorem Pierce.suffix (s : Size a c) (f : Pierce a c h l z P) (w : 1<l)
    (_d : i≤c-2) : H a c P i=c-1-i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  unfold H
  rw [popfull (fun y j r => (f.high s y (by omega) r).mpr (by omega))]
  omega

theorem Pierce.highMove (s : Size a c) (pl : ProtectedLaw a c)
    (f : Pierce a c h l z P) (d : a+(c-2)≤i) (v : i≤2*a-3) (p : P i) :
    won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.range; have := f.top; have := f.odd; have := f.lo; have := f.hi; have := f.key
  obtain ⟨j,b,u,e,w⟩ : ∃ j, 0<j ∧ j<h ∧ j≠l ∧
      (l%2=1 ∧ j=l+1 ∨ j%2=1 ∧ l=j+1) := by
    by_cases b : l%2=1
    · exact ⟨l+1,by omega,by omega,by omega,.inl ⟨b,rfl⟩⟩
    exact ⟨l-1,by omega,by omega,by omega,.inr ⟨by omega,by omega⟩⟩
  have q := (f.row (2*a+j) (by omega)).mpr ⟨by omega,by omega⟩
  have n : T a (duo a c P i (2*a+j)) a +1=T a P a :=
    popDrop (by omega) (by omega) q (by
      intro y g r
      rw [duoEq]; apply and_congr_right; intro py
      have := (f.row _ g).mp py; unfold D; omega)
  have y := f.count s (i:=a) (by omega)
  have g : above a (duo a c P i (2*a+j))+1=above a P :=
    popDrop (by omega) (by omega) p (fun y g r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have o := (f.low s).2.2
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P i (2*a+j))
  refine wReturn pl (duoFrame f.toFrame (by omega) (by omega))
    (fun y p => f.bound s y p.1.1)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((f.row _ (by omega)).mpr ⟨by omega,by omega⟩))
    (fun p => by have := (f.row _ (by omega)).mp p.1.1; omega) (by omega) (by omega) ?_
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.last s))
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.pen s))
    (f.shifted.byEq (by omega) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))) ?_ s
  · unfold U; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact (f.low s).2.1
  intro t g v o pt
  have := (f.row _ (by omega)).mp pt.1.1
  have ne := pt.2; unfold D at ne
  exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    ((f.row _ (by omega)).mpr ⟨by omega,by omega⟩)

end
end NearPass.Anchor.Spine
