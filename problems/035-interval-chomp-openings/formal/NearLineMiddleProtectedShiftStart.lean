import NearLineMiddleProtectedShiftWin
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem twoGaps (d : l≤x) (e : x<y) (v : y<r)
    (f : ∀ z, l≤z → z<r → (P z ↔ z≠x ∧ z≠y)) : pop P l r + 2 = r-l := by
  rw [Gap.add _ (j:=y) (by omega) (by omega)]
  have := cutCount (P:=P) d e (by intro z a b; rw [f _ a (by omega)];exact (and_iff_left (by omega)))
  have := cutCount (P:=P) (Nat.le_refl y) v (by intro z a b; rw [f _ (by omega) b];exact (and_iff_right (by omega)))
  omega

theorem chooseU (s : Size a c) (h : j≤a-3) (l : t<c-2) (e : t%2=0) :
    ∃ i, t<i ∧ i<c-2 ∧ i%2=1 ∧ j≤k a c+i ∧ (∀ y, t<y → y<i → y%2=0 → k a c+y≤j) := by
  have := s.width; have := s.offset; have := s.even
  unfold k
  by_cases b : j≤a+1-c+(t+1)
  · exact ⟨t+1,by omega,by omega,by omega,b,by intro y l m;omega⟩
  by_cases f : (j-(a+1-c))%2=1
  · exact ⟨j-(a+1-c),by omega,by omega,f,by omega,by intro y l m;omega⟩
  exact ⟨j-(a+1-c)+1,by omega,by omega,by omega,by omega,by intro y l m;omega⟩

theorem shifted (s : Size a c) (m : (c-2)+(c-1)≤j) (h : j≤a-3)
    (l : t<c-2) (e : t%2=0) (q : t<i) (u : i<c-2) (o : i%2=1)
    (r : j≤k a c+i) (b : ∀ y, t<y → y<i → y%2=0 → k a c+y≤j)
    (f : Frame a c P) (d : ∀ z, P z → z<2*a+t) (g : ∀ z, 2*a≤z → z<2*a+t → P z)
    (v : ∀ z, a≤z → z<2*a → (P z ↔ z≠a+t ∧ z≠a+i ∧ z≠a+j)) :
    Shift a c t P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  have high : ∀ z, a+(c-2)≤z → z<2*a → (P z ↔ z≠a+j) := by
    intro z a' b';rw [v _ (by omega) b'];omega
  have low : ∀ z, a+t≤z → z<a+(c-2) → (P z ↔ z≠a+t ∧ z≠a+i) := by
    intro z a' b';rw [v _ (by omega) (by omega)];omega
  refine ⟨f,l,e,d,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z a' b' o'; rw [v _ a' (by omega),v _ (by omega) (by omega)]; omega
  · intro z a' b' o'; exact iff_of_true (g _ a' b') (g _ (by omega) (by omega))
  · have := twoGaps (by omega) (by omega) (by omega) low; omega
  · have := cutCount (by omega) (by omega) high; omega
  · rw [popfull (by intro z a' b';exact (high _ (by omega) b').mpr (by omega))];omega
  · rw [popfull (by intro z a' b';exact (high _ a' (by omega)).mpr (by omega))];omega
  intro y a' b' z
  unfold H
  by_cases jy : i<y
  · have := twoGaps (P:=P) (l:=a+t) (r:=a+y) (x:=a+t) (y:=a+i)
      (by omega) (by omega) (by omega) (fun z hh nn=>low z hh (by omega))
    rw [popfull (by intro z a' b'; exact (high _ (by unfold k at *;omega) b').mpr (by omega))]
    unfold k at *; omega
  have := cutCount (P:=P) (l:=a+t) (r:=a+y) (x:=a+t) (by omega) (by omega) (by
    intro z hh nn; rw [low z hh (by omega)]; omega)
  have := b y a' (by omega) (by omega)
  have := cutCount (x:=a+j) (l:=a+k a c+y) (r:=2*a) (P:=P) (by omega) (by omega)
    (fun z hh nn=>high z (by unfold k at *;omega) nn)
  unfold k at *; omega

#print axioms shifted
end
end NearPass.Guarded
