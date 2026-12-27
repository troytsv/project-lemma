import ArchSpanNotchStop
import ArchSpanNotchTip
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Notch.loss (s : Data a c k n) (h : Notch a c k P) : Loss a c off P := by
  have :=s.ranges
  obtain ⟨_,v₀,_,w₀,t⟩:=h.stats s
  apply Interval.recursion.mpr
  refine ⟨id,?_⟩;rintro ⟨x,u⟩
  have p:=u.1
  by_cases l:x<lo a k
  · exact quiet s h.toRoom (fun ⟨_,q⟩=>q.elim (fun e=>e.1 t) (fun e=>by omega)) l u
  by_cases g:x<lo a k+a
  · exact h.start s (by omega) g p u
  rcases (h.allY _ (by omega)).mp p with q|⟨l,d⟩|q
  · by_cases b:x=lo a k+a
    · exact (h.join (i:=lo a k+1) s (.inr ⟨b,rfl⟩)).reject u
    have f:P (lo a k+a):=(h.allY _ (by omega)).mpr (.inl (by omega))
    obtain ⟨h₀,h₁,_,_,h₄⟩:=highStroke s (by omega) (by omega) p
    have top:¬P (hi a+a):=fun p=>by have :=(h.allY _ (by omega)).mp p;omega
    exact spoil s h.toRoom (by omega) ⟨fun p=>top p.1,
      .inr ⟨h₀.mpr t,by omega,lo a k,⟨Nat.le_refl _,by omega,⟨f,by unfold D;omega⟩,
        fun _ i j=>by omega⟩,by omega⟩⟩ u
  · exact (h.pair s l d).reject u
  subst x
  exact ((h.pair s (Nat.le_refl _) (by omega)).flip (by unfold D;omega)).reject u

theorem firstZ (s : Data a c k n) (h : Room a c b P) (full : hi a+2*a≤b) :
    Answer a c P (lo a k+2*a) (lo a k+2) := by
  have :=s.ranges
  apply h.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  have f:Floor a c k P:=⟨h.toReady,fun _ u v=>h.haveAt _ u (by omega)⟩
  apply Notch.loss s
  refine ⟨shared2 s f (by omega) (by omega),?_,?_⟩
  · intro i l d;rw [duo_eq,and_iff_right (h.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  intro i l
  by_cases u:i<hi a+2*a
  · rw [duo_eq,and_iff_right (h.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  apply iff_of_false _ (by omega)
  exact fun p=>p.2 (by unfold D;omega)
#print axioms firstZ
end Span
end
end Current.Wide.Arch

