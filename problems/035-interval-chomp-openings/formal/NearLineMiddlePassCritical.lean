import NearLineMiddlePassZ
import NearLineMiddleAnchorSpec
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Critical (a c : Nat) : Prop where
  near : ∀ P, full a c P →
    (goodAt a c off P (2*a+(a+1-c-3)) ↔ pop P (4*a+(c-2)) (4*a+(a+1-c-3))%2=0)
  rebound : ∀ P, After a c false P → ¬goodAt a c off P (2*a+(k a c-3))
  bridge : ∀ P, full a c P → locked a c P → ∀ i, i=k a c-1 ∨ i=k a c+1 →
    Loss a c off (duo a c P (2*a+i) (z a))
  isolated : ∀ P, full a c P → ∀ i, k a c+3≤i → i≤a-6 → i%2=1 →
    Loss a c off (duo a c P (2*a+i) (3*a+(c-2)))
  last : ∀ P, After a c true P → ∀ i, i=k a c-3 ∨ i=k a c-1 →
    Loss a c off (duo a c P (2*a-1) (2*a+i))
  holes : ∀ P, After a c false P → ∀ i, i=k a c-1 ∨ i=k a c+1 →
    Loss a c off (duo a c P (2*a+1) (2*a+i))
  point : ∀ y P, After a c y P →
    Loss a c off (duo a c P (apex a) (3*a+(c-2)))
  cap : ∀ P, full a c P →
    (goodAt a c off P (apex a) ↔ pop P (5*a-3-c) (5*a-4)%2=0)
  corner : ∀ y P, After a c y P → ∀ x, oddRange a c y x →
    ∀ w, low a c y≤w → w<x+2*a → Loss a c off (duo a c P x w)

theorem refute (g : goodAt a c off (cut a c P x) y) : ¬goodAt a c off P x :=
  fun w => (recursion.mp w.2).2 ⟨_,g⟩

theorem dpRaw (s : Size a c) (ch : Critical a c) (h : full a c P)
    (l : k a c+3≤i) (r : i≤a-6) (o : i%2=1) : pair a c P (2*a+i) (3*a+(c-2)) := by
  have := s.width; have := s.offset
  have j : c-1<k a c := by unfold k;omega
  exact both (h.2.1 _ (by omega) (.inr (by omega))) (h.2.1 _ (by omega) (.inr (by omega)))
    (by omega) (by omega) (by omega) (ch.isolated P h i l r o)

theorem rawPair (s : Size a c) (ch : Critical a c) (h : full a c P) (g : locked a c P)
    (l : i=k a c-1 ∨ i=k a c+1) : pair a c P (2*a+i) (z a) := by
  have := s.width; have := s.offset;unfold k at l
  exact both (h.2.1 _ (by omega) (.inr (by omega))) (h.2.1 _ (by unfold z;omega) (.inr (by unfold z;omega)))
    (by unfold z;omega) (by unfold z;omega) (by unfold z;omega) (ch.bridge P h g i l)

theorem simpleRaw (s : Size a c) (com : Common a c) (ch : Critical a c) (h : full a c P)
    (g : locked a c P) (l : a≤x) (r : x<4*a-3)
    (noY : x≠move a true) (noO : x≠move a false) (noH : x≠apex a) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have eq : k a c=a+1-c := rfl
  have f := initialZone s h
  have b : ∀ z, a≤z → z<4*a-3 → P z := fun z i j=>h.2.1 _ j (.inr (by omega))
  have u : x≠3*a ∧ x≠3*a-2 ∧ x≠3*a-4 := ⟨noO,noY,noH⟩
  by_cases dd : 3*a<x
  · rw [show x=3*a+(x-3*a) by omega]
    by_cases d : x-3*a=c-2
    · rw [d]; exact refute (dpRaw (i:=k a c+3) s ch h (by omega) (by omega) (by omega)).2
    obtain ⟨_,p⟩ := f.dReply s com.mid com.pt (by omega) (by omega) d
    exact refute p.2
  by_cases bb : x<2*a
  · rw [show x=a+(x-a) by omega]
    exact f.bWins s com (by omega) (b _ (by omega) (by omega)) (b _ (by omega) (by omega))
      (.inl (b _ (by omega) (by omega)))
  by_cases last : x=3*a-1
  · rw [last];exact refute (f.xPair s com.mid (b _ (by omega) (by omega)) (b _ (by omega) (by omega))).2
  by_cases t : x=z a
  · rw [t];exact refute (rawPair s ch h g (.inl rfl)).2
  unfold z at t
  rw [show x=2*a+(x-2*a) by omega]
  by_cases lo : x-2*a<c-2
  · exact refute (com.lo f lo (.inr (b _ (by omega) (by omega))))
  by_cases ce : x-2*a≤k a c-4 ∨ (x-2*a)%2=0
  · obtain ⟨_,p⟩ := f.cReply s com.pt (by omega) (by omega) ce
    exact refute p.2
  by_cases sh : x-2*a=k a c-3
  · rw [sh,eq,ch.near P h,popfull (fun z l v=>g z l (by omega))]
    omega
  by_cases hi : k a c+3≤x-2*a
  · exact refute (dpRaw s ch h hi (by omega) (by omega)).1
  exact refute (rawPair (i:=x-2*a) s ch h g (by omega)).1

end
end NearPass.Band
