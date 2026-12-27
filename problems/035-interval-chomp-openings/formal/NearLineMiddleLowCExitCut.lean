import NearLineMiddleLowCExitPair
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {w g h u a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem betweenPop (e : l≤i) (f : j≤r)
    (rule : ∀ z, l≤z → z<r → (P z ↔ i≤z ∧ z<j)) : pop P l r=j-i := by
  by_cases h : i≤j
  · rw [Gap.add _ (j:=i) e (by omega),Gap.add _ (l:=i) (j:=j) h f,
      pop0 (r:=i) (by intro z l r p;have := (rule _ l (by omega)).mp p;omega),
      popfull (l:=i) (r:=j) (fun z l r => (rule _ (by omega) (by omega)).mpr ⟨l,r⟩),
      pop0 (l:=j) (by intro z l r p;have := (rule _ (by omega) r).mp p;omega)]
    omega
  rw [pop0 (by intro z l r p;have := (rule _ l r).mp p;omega)];omega

structure Trim (a c w v g h : Nat) (P : Board) : Prop where
  dock : Dock a c w P
  le : v≤w
  ev : v%2=0
  sep : v≤g
  od : g%2=1
  lim : h≤w
  top : h%2=1
  void : w=c-4 → h≤g
  shape : ∀ z, 2*a≤z → (P z ↔ z<2*a+v ∨ 2*a+k a c+g≤z ∧ z<2*a+k a c+h)

def Trims (a c w h : Nat) (P : Board) := ∃ v g, Trim a c w v g h P

theorem Trim.bound (s : Size a c) (u : Trim a c w v g h P) (z : Nat) (p : P z) : z<3*a := by
  have := s.width;have := s.offset;have := u.dock.size;have := u.le;have := u.lim
  by_cases d : 2*a≤z
  · have := (u.shape _ d).mp p;unfold k at *;omega
  omega

theorem Trim.even (s : Size a c) (u : Trim a c w v g h P) : T a P a%2=0 := by
  have := s.width;have := s.offset;have := u.dock.size;have := u.le;have := u.lim
  have := u.od;have := u.top;have := u.ev;have km : k a c=a+1-c := rfl
  rw [counts s];unfold L F
  rw [betweenPop (i:=2*a) (j:=2*a+v) (by omega) (by omega)
    (by intro z l r;rw [u.shape _ l]; omega),
    betweenPop (i:=2*a+k a c+g) (j:=2*a+k a c+h) (by omega) (by omega)
    (by intro z l r;rw [u.shape _ (by omega)]; omega)]
  omega

theorem Trim.cAnswer (s : Size a c) (tw : TwoRowsLaw a c) (u : Trim a c w v g h P)
    (p : 0<v) (l : 2*a≤x) (t : P x) : ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have := u.dock.size;have := u.le;have := u.lim
  have := u.od;have := u.top;have := u.ev;have := u.sep;have km : k a c=a+1-c := rfl
  have q := (u.shape (2*a) (by omega)).mpr (by omega)
  have y := (u.shape (2*a+1) (by omega)).mpr (by omega)
  refine pairByZero s tw u.dock.toFrame (u.bound s) q y u.dock.n (u.even s) ?_ l t
  let Q := duo a c P (2*a) (2*a+1)
  have a' (z : Nat) (b : 2*a≤z) (r : z<2*a+k a c) : Q z ↔ 2*a+2≤z ∧ z<2*a+v := by
    unfold Q;rw [cutBoth s b (by omega),u.shape _ b];omega
  have b' (z : Nat) (b : 2*a+k a c≤z) (r : z<3*a) : Q z ↔ 2*a+k a c+g≤z ∧ z<2*a+k a c+h := by
    unfold Q;rw [cutBoth s (by omega) r,u.shape _ (by omega)];omega
  have r : F a c Q%2=0 := by
    unfold F
    rw [betweenPop (i:=2*a+k a c+g) (j:=2*a+k a c+h) (by omega) (by omega) b'];omega
  have n : L a c Q%2=0 := by
    unfold L;rw [betweenPop (by omega) (by omega) a'];omega
  apply Two.bothEven s (bothN s u.dock.n) n r
  intro j b t o
  by_cases e : j≤v
  · change Two.V a c Q j%2≠1
    unfold Two.V;rw [betweenPop (i:=2*a+k a c+g) (j:=2*a+k a c+h) (by omega) (by omega)
      (fun z b r => b' z (by omega) r)];omega
  change T a Q j%2=1 at o
  unfold T at o
  rw [betweenPop (i:=2*a+2) (j:=2*a+v) (by omega) (by omega)
    (fun z b r => a' z b (by omega))] at o;omega

#print axioms Trim.cAnswer

end
end NearPass.LowC
