import EightEndBase
import EightHeadNextNest
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a x : Nat} {P : Board}
set_option maxHeartbeats 1300000

namespace End
variable (h : Last a P)
include h

/-- With the final point present and even upper count, removing an isolated
end point preserves the upper part. Otherwise the reply is already nested. -/
theorem Last.evenUpper (u : pop P a (2*a)%2=0) :
    Loss a 8 (Fedge a) P ↔ pop P 0 a%2=0 := by
  induction eqN : pop P 0 a using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have lo:=h.lo
    have nr : NestRule a := fun {_} => nest lo
    have down (x) (p : P x) (l : x<a) (t : Last a (cut a 8 P x))
        (b : pop (cut a 8 P x) a (2*a)%2=0) :
        Loss a 8 (Fedge a) (cut a 8 P x) ↔ n%2=1 := by
      have d:=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) l p
      rw [ih _ (by omega : pop (cut a 8 P x) 0 a<n) t b rfl]
      omega
    constructor
    · intro w
      by_cases v:n%2=0
      · exact v
      have start : P 0:=Classical.byContradiction fun off => h.absent nr off (by omega) w
      obtain ⟨y,k,l,p⟩:=h.isolated start (by omega)
      have t:=h.keep (x:=y) (by unfold D;omega)
      have eq : pop (cut a 8 P y) a (2*a)=pop P a (2*a):=by
        apply popEq
        intro z i j
        exact ⟨fun q=>q.1,fun q=>⟨q,by have :=h.cap z q;unfold D;omega⟩⟩
      exact False.elim ((recursion.mp w).2 ⟨y,p,(down y p l t (by omega)).mpr (by omega)⟩)
    intro v
    refine recursion.mpr ⟨h.quiet,?_⟩
    rintro ⟨x,p,w⟩
    have b:=h.cap x p
    by_cases top:D a 8 x (a+(a-7))
    · obtain ⟨_,g,e⟩:=(nest lo (Front.cutAt h.f (Nat.zero_le _)) (h.noLast top)).mp w
      by_cases l:x<a
      · have :=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) l p;omega
      have :=dPop (a:=a) (c:=8) (by omega) (by omega:a≤x) (by omega:x<2*a) p;omega
    have t:=h.keep top
    by_cases l:x<a
    · have g:=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) l p
      by_cases e:x=0
      · exact t.absent nr (fun q=>q.2 (.inl e)) (by omega) w
      have eq : pop (cut a 8 P x) a (2*a)=pop P a (2*a):=by
        apply popEq
        intro z i j
        exact ⟨fun q=>q.1,fun q=>⟨q,by have :=h.cap z q;unfold D at top ⊢;omega⟩⟩
      have :=(down x p l t (by omega)).mp w
      omega
    have :=dPop (a:=a) (c:=8) (by omega) (by omega:a≤x) (by omega:x<2*a) p
    exact t.oddUpper nr (by rw [cPop (by omega) (.inr (by omega))];omega) (by omega) w

/-- Removing the second mark deletes precisely the last upper point. -/
theorem Last.oddBoth (m : pop P (a-8) (a-2)%2=1) (g : pop P 0 a%2=1)
    (u : pop P a (2*a)%2=1) : ¬Loss a 8 (Fedge a) P := by
  have := h.lo
  have y : P (a-7) := h.pred (by omega) (.inr (by omega))
  intro w
  refine (recursion.mp w).2 ⟨_,y,(nest h.lo (Front.cutAt h.f (Nat.zero_le _))
    (h.noLast (by unfold D;omega))).mpr ⟨?_,?_,?_⟩⟩
  · have :=dPop (a:=a) (c:=8) (l:=a-8) (r:=a-2) (by omega) (by omega) (by omega) y
    exact fun k=>by have :=k.1;omega
  · have :=dPop (a:=a) (c:=8) (l:=0) (r:=a) (by omega) (by omega) (by omega) y
    omega
  have : pop (cut a 8 P (a-7)) a (2*a)+1=pop P a (2*a):=by
    apply popDrop (by omega) (by omega) h.top
    intro z l r
    apply and_congr_right
    intro p
    have :=h.cap z p;unfold D;omega
  omega

end End

theorem removed (lo:31≤a) (odd:a%2=1) (f:Front a 8 (hole (a-15) (a-8)) 0 P)
    (clip:∀ z,P z→z≤a+(a-7)) (mark:∀ z,a-8≤z→z<a-2→(P z↔z≠a-6)) :
    Loss a 8 (Fedge a) P ↔ pop P 0 a%2=0 ∧ pop P a (2*a)%2=0 := by
  have gap : ¬P (a-6):=fun p=>(mark _ (by omega) (by omega)).mp p rfl
  by_cases t:P (a+(a-7))
  · have h : End.Last a P:=⟨lo,odd,f,clip,t,gap⟩
    by_cases b:pop P a (2*a)%2=0
    · exact (h.evenUpper b).trans (and_iff_left b).symm
    refine iff_of_false ?_ (fun h=>b h.2)
    by_cases g:pop P 0 a%2=0
    · exact h.oddUpper (fun {_}=>nest lo) g (by omega)
    apply h.oddBoth _ (by omega) (by omega)
    have m : pop P (a-8) (a-2)+1=pop allPts (a-8) (a-2):=by
      apply popDrop (x:=a-6) (by omega) (by omega) trivial
      intro z l u
      exact (mark z l u).trans (and_iff_right trivial).symm
    rw [popfull (P:=allPts) (by intro _ _ _;trivial)] at m
    omega
  have q : ¬Fedge a P:=by
    rintro ⟨_,v|v⟩
    · exact gap v
    exact v.mp ((mark _ (by omega) (by omega)).mpr (by omega))
      ((mark _ (by omega) (by omega)).mpr (by omega))
  exact (nest lo f (fun z p=>Nat.lt_of_le_of_ne (clip _ p) (fun e=>t (e ▸ p)))).trans
    (and_iff_right q)

#print axioms End.Last.evenUpper
#print axioms End.Last.oddBoth
#print axioms removed
end
end Interval.Eight.Next
