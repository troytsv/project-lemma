import NearLineFansFrame
import NearLineMiddleProtectedSpec
import NearLineMiddlePassPairs
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Band
namespace Line

theorem clip (h : Line a c n P) (s : Size a c)
    (l : 2*c-3≤j) (u : j≤a-3) (g : Frame a c Q)
    (sub : ∀ z,Q z → cut a c P (a+j) z)
    (incl : ∀ z,z<2*a+(c-2) → cut a c P (a+j) z → Q z)
    (pt : ProtectedTarget a c) :
    Loss a c off Q ↔ T a Q a%2=0 ∧ pop Q (3*a) (3*a+j)%2=0 := by
  have :=s.width;have :=s.offset
  apply pt g (by omega) u
  · intro i t
    exact ⟨fun b=>by have d:=(sub _ b).2;unfold D at d;omega,
      fun b=>incl _ (by omega) ⟨h.row _ (by omega) (by omega),by unfold D;omega⟩⟩
  · exact fun i t=>incl _ (by omega) ⟨h.before s (by omega) (by omega),by unfold D;omega⟩
  intro z p
  have d:=(sub _ p).2;unfold D at d;omega

theorem thirdCount (h : Line a c n P) (s : Size a c)
    (l : 2*c-3≤j) (u : j≤a-3) :
    T a (cut a c P (a+j)) a = if j=2*c-3 then j else j-1 := by
  have :=s.width;have :=s.offset
  unfold T
  rw [Gap.add _ (j:=2*a+j) (by omega) (by omega),
    pop0 (l:=2*a+j) (by intro z d t p;have b:=p.2;unfold D at b;omega),Nat.add_zero,
    cPop (show 2*a+j≤a+j+a by omega) (.inl (by omega))]
  split
  · rw [popfull (fun _ d t=>h.before s d (by omega))];omega
  have :=cutCount (x:=2*a+(2*c-3)) (P:=P) (l:=2*a) (r:=2*a+j) (by omega)
    (by omega) (fun _ d t=>h.third _ d (by omega))
  omega

theorem fourthCount (h : Line a c n P) (s : Size a c)
    (l : 2*c-1≤j) (u : j≤a-3) :
    pop (cut a c P (a+j)) (3*a) (3*a+j)=2*c-3-(j-(c-1)) := by
  have :=s.width;have :=s.offset
  rw [Gap.add _ (j:=3*a+(j-(c-1))) (by omega) (by omega),
    Gap.add _ (l:=3*a+(j-(c-1))) (j:=3*a+(2*c-3)) (by omega) (by omega),
    pop0 (l:=3*a) (by intro z d t p;have b:=p.2;unfold D at b;omega),
    pop0 (l:=3*a+(2*c-3)) (by intro z d t p;have :=h.above s p.1 (by omega);omega),
    popfull (l:=3*a+(j-(c-1))) (fun _ d t=>⟨h.fourth _ (by omega) (by omega)
      (by omega) (by omega),by unfold D;omega⟩)]
  omega

theorem high (h : Line a c n P) (s : Size a c) (pt : ProtectedTarget a c)
    (l : 2*c-3≤j) (u : j≤a-3) : ¬goodAt a c off P (a+j) := by
  have :=s.width;have :=s.offset;have :=s.even
  intro g
  have w:=(h.clip s l u (h.toFrame.keep (by omega)) (fun _=>id) (fun _ _=>id) pt).mp g.2
  rw [h.thirdCount s l u] at w
  have :=h.fourthCount s (j:=j) (by split at w <;> omega) u
  split at w <;> omega

end Line

end
end NearPass.Fans
