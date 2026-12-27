import NearLineMiddleHallPure
import NearLineMiddleHallBandSpec
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


variable {I : Mark}

def L (a c : Nat) (P : Board) := pop P (2*a) (2*a+k a c)
def F (a c : Nat) (P : Board) := pop P (2*a+k a c) (3*a)
def Far (a c : Nat) (P : Board) := ∀ i, P i → 2*a≤i → 2*a+k a c≤i
def Answer (a c : Nat) (I : Mark) (P : Board) :=
  ¬Loss a c off P ∨ ∃ y, P y ∧ I (cut a c P y)

structure Rows (a c : Nat) (P : Board) : Prop extends Frame a c P where
  bound : ∀ i, P i → i<3*a
  zero : P a
  gap : ¬P (2*a)

structure Even (a c : Nat) (P : Board) : Prop extends Rows a c P where
  evenB : above a P%2=0
  evenC : T a P a%2=0

theorem done (q : P y) (w : Loss a c off (cut a c P y)) : ¬Loss a c off P :=
  fun h => (recursion.mp h).2 ⟨_,q,w⟩

theorem cMove (s : Size a c) (l : 2*a≤x) (h : z<3*a) :
    cut a c P x z ↔ P z ∧ z≠x := by
  have := s.width
  unfold cut; apply and_congr_right; intro _; unfold D; omega

theorem bMove (s : Size a c) (l : a≤x) (h : x<2*a) (lo : 2*a≤z) (hi : z<3*a) :
    cut a c P x z ↔ P z ∧ (z<x+a ∨ x+a+k a c≤z) := by
  have := s.width; have := s.offset
  unfold cut; apply and_congr_right; intro _; unfold D k; omega

theorem forced (s : Size a c) (f : Frame a c P) (p : P z) (_l : 2*a≤z) (_h : z<3*a)
    (u : 2*a+i≤z) (v : z<2*a+i+k a c) : P (a+i) := by
  have := s.width; have := s.offset
  apply f.field.2.2 z p _ (.inr (by omega))
  unfold k at v; unfold D; omega

theorem farForced (s : Size a c) (f : Frame a c P) (p : P z)
    (l : 2*a+k a c≤z) (h : z<3*a) : P (a+(c-1)) ∧ P (a+k a c) := by
  have := s.width; have := s.offset
  unfold k at l ⊢
  constructor <;> apply forced s f p (by omega) h (by omega) <;> unfold k <;> omega

theorem counts (s : Size a c) (P : Board) : T a P a = L a c P + F a c P := by
  have := s.width; have := s.offset
  unfold T L F
  rw [show 2*a+a=3*a by omega]
  exact Gap.add _ (by unfold k; omega) (by unfold k; omega)

theorem Rows.keep (u : Rows a c P) (l : a<x) : Rows a c (cut a c P x) :=
  ⟨u.toFrame.keep (by omega), fun i p => u.bound i p.1,
    survives u.zero (by omega) (by omega),fun p => u.gap p.1⟩

theorem evenPair (u : Even a c P) (l : 2*a≤x) (r : 2*a≤y) (p : P x)
    (q : P y) (ne : y≠x) : Even a c (duo a c P x y) := by
  have k := u.bound _ p; have j := u.bound _ q
  have b : above a (duo a c P x y)=above a P :=
    Eq.trans (cPop (by omega) (by omega)) (cPop (by omega) (by omega))
  have n : T a (cut a c P x) a + 1=T a P a := dPop (by omega) l (by omega) p
  have m : T a (duo a c P x y) a + 1=T a (cut a c P x) a :=
    dPop (by omega) r (by omega) (survives q ne (by omega))
  have := u.evenC
  exact ⟨(u.toRows.keep (by omega)).keep (by omega), b.symm ▸ u.evenB, by omega⟩

theorem opposite (u : Even a c P) (l : 2*a≤x) (p : P x) :
    ∃ y, 2*a≤y ∧ P y ∧ y≠x := by
  have := u.bound _ p
  obtain ⟨y,j,_,q,k⟩ := popOther l (by omega) p u.evenC
  exact ⟨_,j,q,k⟩

theorem usePair (u : Even a c P) (l : 2*a≤x) (_r : 2*a≤y)
    (q : P y) (ne : y≠x) (w : I (duo a c P x y)) : Answer a c I (cut a c P x) :=
  .inr ⟨_,survives q ne (by have := u.bound _ q; omega),w⟩

theorem defend (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (step : ∀ Q, I Q → Even a c Q ∧ ∀ x, a≤x → Q x → Answer a c I (cut a c Q x))
    (u : I P) : Loss a c off P := by
  induction e : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    obtain ⟨f,h⟩ := step P u
    apply recursion.mpr
    refine ⟨fun h => h,?_⟩
    rintro ⟨x,p,r⟩
    by_cases l : x<a
    · exact free0 s ll hl f.toFrame f.zero f.gap x l ⟨p,r⟩
    rcases h x (by omega) p with n|⟨y,q,w⟩
    · exact n r
    have v := dropSize a c p _ (f.bound _ p)
    have j := dropSize a c q _ (f.bound _ q.1)
    exact done q (ih _ (by omega) w rfl) r

theorem oddPure (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (o : above a P%2=1) (v : ∀ z, P z → z<2*a) :
    ¬Loss a c off P := by
  intro h; have := ((pure s ll hl f v).mp h).1; omega

theorem clear (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Rows a c P) (o : above a P%2=1) (l : a<x) (r : x<2*a) (p : P x)
    (v : ∀ z, P z → 2*a≤z → x+a≤z ∧ z<x+a+k a c) :
    ¬Loss a c off P := by
  have f := u.keep l
  have n : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) r p
  apply done p
  refine (pure s ll hl f.toFrame ?_).mpr ⟨by omega,free0 s ll hl f.toFrame f.zero f.gap⟩
  intro z q
  by_cases i : z<2*a
  · exact i
  have := v z q.1 (by omega); have := ((bMove s (by omega) r (by omega) (u.bound z q.1)).mp q).2
  omega

end
end NearPass.Hall
