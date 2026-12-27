import NearLineMiddleLowCPadDone
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure Live (a c : Nat) (P : Board) : Prop extends Frame a c P where
  zero : P a
  one : P (a+1)
  two : P (a+2)
  three : ¬P (a+3)
  full : ∀ z, a+(c-2)≤z → z<2*a → (P z ↔ z≠a+(c-1))
  n : above a P%2=0
  low : U a P (c-2)%2=0
  high : ∀ z, 2*a≤z → (P z ↔ z=2*a ∨ z=2*a+2 ∨ z=3*a)

theorem Live.ct (s : Size a c) (u : Live a c P) : T a P a=2 := by
  have := s.width; have := s.offset
  unfold T;rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
    popSingle (l:=2*a) (r:=2*a+2) (x:=2*a) (by omega) (by omega)
      ((u.high _ (by omega)).mpr (by omega)) (by
        intro z l r p; have := (u.high _ l).mp p;omega),
    popSingle (l:=2*a+2) (x:=2*a+2) (by omega) (by omega)
      ((u.high _ (by omega)).mpr (by omega)) (by
        intro z l r p;have := (u.high _ (by omega)).mp p;omega)]

theorem Live.last (s : Size a c) (u : Live a c P) : P (2*a-1) := by
  have := s.width; have := s.offset
  exact (u.full _ (by omega) (by omega)).mpr (by omega)

theorem Live.toPad (s : Size a c) (u : Live a c P)
    (l : a+3≤x) (r : x<a+(c-2)) (p : P x) (g : P (a+(c-3)) → x=a+(c-3)) :
    Pad a c (duo a c P (3*a) x) := by
  have := s.width;have := s.offset
  let Q := duo a c P (3*a) x
  change Pad a c Q
  have m (z : Nat) (l : z≤2*a+2) : Q z ↔ P z ∧ z≠x := by
    unfold Q;rw [duoBefore (by omega) (by omega), and_iff_right (show z≠3*a by omega)]
  have n : above a Q+1=above a P := by
    rw [show above a P=above a (cut a c P (3*a)) from Eq.symm (cPop (by omega) (by omega))]
    exact dPop (by omega) (by omega) (by omega) (survives p (by omega) (by omega))
  have h : U a Q (c-2)+1=U a P (c-2) := popDrop (by omega) r p (fun z _ j => m z (by omega))
  have := u.low;have := u.n
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),
    (m _ (by omega)).mpr ⟨u.zero,by omega⟩,(m _ (by omega)).mpr ⟨u.one,by omega⟩,
    (m _ (by omega)).mpr ⟨(u.high _ (by omega)).mpr (by omega),by omega⟩,
    (m _ (by omega)).mpr ⟨(u.high _ (by omega)).mpr (by omega),by omega⟩,?_⟩,
    (m _ (by omega)).mpr ⟨u.two,by omega⟩,fun t => u.three t.1.1,?_,?_,by omega,by omega⟩
  · intro z t b; have := (u.high _ b).mp t.1.1;unfold Q duo cut D at t;omega
  · intro t;have := g t.1.1;exact t.2 (.inl this)
  intro z b r; unfold k at b
  exact (m _ (by omega)).mpr ⟨(u.full _ (by omega) r).mpr (by omega),by omega⟩

theorem Live.takeD (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (u : Live a c P) : ¬Loss a c off (cut a c P (3*a)) := by
  have := s.width; have := s.offset
  obtain ⟨x,l,r,p,g⟩ : ∃ x, a+3≤x ∧ x<a+(c-2) ∧ P x ∧ (P (a+(c-3)) → x=a+(c-3)) := by
    by_cases k : P (a+(c-3))
    · exact ⟨_,by omega,by omega,k,by omega⟩
    have e := u.low
    unfold U at e; rw [Gap.add _ (j:=a+3) (by omega) (by omega),popfull (r:=a+3) (by
      intro z l r
      have : z=a ∨ z=a+1 ∨ z=a+2 := by omega
      rcases this with rfl|rfl|rfl
      · exact u.zero
      · exact u.one
      exact u.two)] at e
    obtain ⟨x,b,r,p,_⟩ := popMin (show pop P (a+3) (a+(c-2))≠0 by omega)
    exact ⟨x,b,r,p,fun t => False.elim (k t)⟩
  exact done (survives p (by omega) (by omega)) (padGood s ll hl hh (u.toPad s l r p g))

theorem Live.recur (s : Size a c) (u : Live a c P)
    (l : a+3≤x) (r : x<a+(c-2)) (p : P x)
    (b : a+3≤y) (v : y<a+(c-2)) (q : P y) (ne : x≠y) :
    Live a c (duo a c P x y) := by
  have := s.width;have := s.offset
  let Q := duo a c P x y
  change Live a c Q
  have m (z : Nat) (l : z≤a+2 ∨ a+(c-2)≤z) (r : z<2*a) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  have n : above a Q+2=above a P := duoCount p q ne (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have d : U a Q (c-2)+2=U a P (c-2) := duoCount p q ne (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := u.low;have := u.n
  refine ⟨duoFrame u.toFrame (by omega) (by omega),(m _ (by omega) (by omega)).mpr u.zero,
    (m _ (by omega) (by omega)).mpr u.one,(m _ (by omega) (by omega)).mpr u.two,
    fun t => u.three t.1.1,fun z l r => (m _ (.inr l) r).trans (u.full _ l r),by omega,by omega,?_⟩
  intro z h;unfold Q;rw [duoEq,u.high _ h];unfold D;omega

end
end NearPass.LowC
