import NearLineMiddleProtectedSpec
import NearLineMiddlePassPairs
import NearLineMiddleHallRows
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Core (a c r : Nat) (P : Board) : Prop extends Frame a c P where
  bound : ∀ z, P z → z<2*a+(c-2)
  pos : 0<r
  le : r≤c-2
  before : ∀ i, i<r → P (2*a+i)
  absent : ¬P (2*a+r)

theorem Core.below (s : Size a c) (u : Core a c r P) (l : i<r) : P (a+i) := by
  have := s.width; have := s.offset; have := u.le
  exact Hall.forced s u.toFrame (u.before i l) (by omega) (by omega) (by omega) (by unfold k; omega)

theorem Core.b0 (s : Size a c) (u : Core a c r P) : P a := u.below s u.pos
theorem Core.c0 (u : Core a c r P) : P (2*a) := u.before _ u.pos

theorem firstFull (u : Core a c r P) : T a P r=r := by
  unfold T; rw [popfull (by intro z l j; rw [←Nat.add_sub_of_le l]; exact u.before _ (by omega))]
  omega

theorem Core.lower (s : Size a c) (u : Core a c r P) : U a P r=r := by
  unfold U; rw [popfull (by intro z l j; rw [←Nat.add_sub_of_le l]; exact u.below s (by omega))]
  omega

theorem Core.total (s : Size a c) (u : Core a c r P) : T a P a=T a P (c-2) := by
  have := s.width
  unfold T
  rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),pop0 (l:=2*a+(c-2))
    (by intro z i _ p; have := u.bound _ p; omega),Nat.add_zero]

theorem free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (u : Core a c r P)
    (side : P (2*a-1) → P (2*a-2)) (h : T a P a%2=0 ∨ U a P (c-2)%2=0) : AFree a c P := by
  have := s.width; have := s.offset
  have b := u.b0 s
  apply classify s ll hl u.toFrame
  · rintro x j ⟨e,_,⟨_,m,_,mi,o⟩|⟨_,z,g,w⟩⟩
    · exact mi.2 0 (by omega) b
    by_cases i : x=c-2
    · subst x; rw [u.total s] at h; omega
    have l : a+k a c+x≤2*a-2 := by unfold k; omega
    have p := side w
    have n : cut a c P (2*a-1) (2*a-2) := survives p (by omega) (by omega)
    have q := dPop (a:=a) (c:=c) (l:=a+k a c+x) (r:=2*a) (by omega) (by omega) (by omega) w
    unfold H at g
    exact popVoid (show pop (cut a c P (2*a-1)) (a+k a c+x) (2*a)=0 by omega) l (by omega) n
  intro y _ h
  obtain ⟨m,_,mi,o,_⟩ := h.minOdd
  exact mi.2 0 (by omega) b

theorem lastH (s : Size a c) (w : P (2*a-1)) : H a c P (c-2)=1 := by
  have := s.offset; have := s.width
  unfold H k
  exact popSingle (by omega) (by omega) w (fun _ _ _ _ => by omega)

theorem winP (s : Size a c) (ll : LowLaw a c) (f : Frame a c P) (w : P (2*a-1))
    (e : U a P (c-2)%2=1) (z : T a P (c-2)%2=1) (p : P (2*a)) : goodAt a c off P (c-2) := by
  have := s.offset; have h := lastH s w
  exact (ll _ f _ (by omega)).mpr ⟨e,by omega,.inr ⟨p,z,h,w⟩⟩

theorem step (s : Size a c) (law : ∀ Q, I Q → ∃ r, Core a c r Q ∧ AFree a c Q ∧
    ∀ x, a≤x → Q x → Answer a c I (cut a c Q x)) (u : I P) : Loss a c off P := by
  have := s.width
  induction e : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    obtain ⟨_,f,h,play⟩ := law P u
    apply recursion.mpr; refine ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases l : x<a
    · exact h x l ⟨p,r⟩
    rcases play x (by omega) p with v|⟨y,q,j⟩
    · exact v r
    have t := dropSize a c p (3*a) (by have := f.bound x p; omega)
    have k := dropSize a c q (3*a) (by have := f.bound y q.1; omega)
    exact done q (ih _ (by omega) j rfl) r

theorem takeBC (s : Size a c) (u : Core a c r P) (l : x<a) :
    ∀ z, 2*a≤z → (cut a c P (a+x) z ↔ P z ∧ z<2*a+x) := by
  have := s.width; have := s.offset
  intro z j; unfold cut; apply and_congr_right
  intro p; have := u.bound _ p; unfold D; omega

theorem cutB (s : Size a c) (u : Core a c r P) (l : x<a) :
    T a (cut a c P (a+x)) a=T a P x := by
  unfold T
  rw [Gap.add _ (j:=2*a+x) (by omega) (by omega),
    pop0 (l:=2*a+x) (by intro z i j p; have := ((takeBC s u l _ (by omega)).mp p).2; omega),Nat.add_zero]
  exact popEq (by intro z i j; rw [takeBC s u l z i]; exact and_iff_left j)

theorem stayB (s : Size a c) (u : Core a c r P) (_x1 : r≤x) (x2 : x<a)
    (none : ∀ i, x≤i → ¬P (2*a+i)) : T a (cut a c P (a+x)) a=T a P a := by
  rw [cutB s u x2]
  unfold T
  rw [Gap.add _ (r:=2*a+a) (j:=2*a+x) (by omega) (by omega),
    pop0 (l:=2*a+x) (by intro z i j q; exact none (z-2*a) (by omega) (by rwa [Nat.add_sub_of_le (by omega : 2*a≤z)])),Nat.add_zero]

#print axioms free
#print axioms step
end
end NearPass.Guarded
