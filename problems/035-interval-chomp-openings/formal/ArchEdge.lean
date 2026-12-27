import ArchBase
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
def Low (P : Pos) (l r : Nat) (d : Bool) : Prop :=
  ∀ y, l≤y → y<r → P y → (∀ t, l≤t → t<y → ¬P t) → y%2=d.toNat

def High (P : Pos) (l r : Nat) (d : Bool) : Prop :=
  ∀ y, l≤y → y<r → P y → (∀ t, y<t → t<r → ¬P t) → (y+1)%2=d.toNat

def Possible (a k n : Nat) (P : Pos) (b i : Nat) (d q : Bool) : Prop :=
  max 1 b≤i ∧ i<n ∧ pop P (2*a+k+(i+1)) (3*a)%2=1 ∧
  pop P (2*a+b) (2*a+i)%2=d.toNat ∧ pop P (3*a+max 1 b) (3*a+i)%2=q.toNat

def Early (a c : Nat) (P : Pos) := ∃ x, x<2*a ∧ goodAt a c off P x

theorem cutLow (s : Size a c k n) (v : i<n) (u : 2*a≤x) (w : x<2*a+k) :
    cut a c P (a+i) x ↔ P x ∧ x<2*a+i := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold cut D; apply and_congr_right;intro;omega

theorem cutHigh (s : Size a c k n) (v : i<n) (u : 2*a+k+1≤x) (w : x<3*a) :
    cut a c P (a+i) x ↔ P x ∧ 2*a+k+(i+1)≤x := by
  obtain ⟨_,_,_,_,_⟩:=s
  unfold cut D; apply and_congr_right;intro;omega

theorem least (s : Size a c k n) (v : i<n) {d : Bool} (h : Low P (2*a) (2*a+(n+1)) d)
    (y) (t : Gap.Least a c (cut a c P (a+i)) y) : y%2=d.toNat := by
  obtain ⟨b,u,p,m⟩:=t
  have := s.wide; have := s.sum
  have q:=(cutLow s v b (by omega)).mp p
  refine h y b (by omega) q.1 ?_
  intro z w k a
  exact m z w k ((cutLow s v w (by omega)).mpr ⟨a,by omega⟩)

theorem greatest (s : Size a c k n) (v : i<n) {d : Bool} (h : High P (2*a+k+1) (3*a) d)
    (y) (t : Gap.Last a c (cut a c P (a+i)) y) : (y+1)%2=d.toNat := by
  obtain ⟨b,u,p,m⟩:=t
  have := s.sum
  have q:=(cutHigh s v (by omega) u).mp p
  refine h y (by omega) u q.1 ?_
  intro z w k a
  exact m z w k ((cutHigh s v (by omega) k).mpr ⟨a,by omega⟩)

theorem need (s : Size a c k n) (h : Ready a c P) (u : i≤k)
    (r : Gap.N a c (cut a c P (a+i))%2=1) : i<n := by
  rw [(counts s h u).2.2.1] at r
  obtain ⟨_,_,_,_,_⟩:=s
  obtain ⟨_,_,_,_⟩:=popPoint (P:=P) (l:=2*a+k+(i+1)) (r:=3*a) (by omega)
  omega
#print axioms greatest
end
end Current.Wide.Arch

