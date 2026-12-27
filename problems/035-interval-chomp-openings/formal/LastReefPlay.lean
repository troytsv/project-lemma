import LastReefCount
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable (e:Edge a c m) (p:Rest a c m P)
include e p

theorem Rest.value (r:countR m P=3) (v:First a m j P) (o:safe j) :
    Loss a c (play a m) P ↔ countB a m P%2=1 ∧ countT m P%2=0 := by
  induction n:count P (10*m+1) using Nat.strongRecOn generalizing P j with
  | ind _ ih =>
    have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
    have :=v.lo
    have recur {x i:Nat} (h:P x) (l:a≤x) (q:First a m i (cut a c P x)) (s:safe i) :
        Loss a c (play a m) (cut a c P x) ↔
          countB a m (cut a c P x)%2=1 ∧ countT m (cut a c P x)%2=0 := by
      have u:=p.cap x h
      obtain ⟨f,t⟩:=p.higher e l r
      have dec:=size_down (Q:=cut a c P x) (fun _ p=>p.1) h
        (fun p=>p.2 (.inl rfl)) (10*m+1) (by omega)
      exact ih _ (n ▸ dec) f t q s rfl
    rw [recursion,and_iff_right (full p.head p.pin)]
    constructor
    · intro no
      have b:countB a m P%2=1:=by
        by_cases b:countB a m P%2=1
        · exact b
        obtain ⟨x,h,l,u,d,z⟩:=p.chooseB e v (by omega)
        have :=dropB e l u h
        exact False.elim (no ⟨x,h,(recur h l (v.stay e l d) o).mpr ⟨by omega,by omega⟩⟩)
      refine ⟨b,?_⟩
      by_cases t:countT m P%2=0
      · exact t
      obtain ⟨x,l,u,h⟩:=popPoint (show countT m P≠0 by omega)
      have :=dropT e l u h
      exact False.elim (no ⟨x,h,(recur h (by omega) (v.stay e (by omega) (by omega)) o).mpr
        ⟨by omega,by omega⟩⟩)
    rintro ⟨b,t⟩ ⟨x,h,d⟩
    rcases p.part e h with f|f|f|⟨l,u⟩|⟨l,u⟩
    · exact p.low e v o r f ⟨h,d⟩
    · exact p.rBlock e v o r f.1 f.2 ⟨h,d⟩
    · subst x;exact p.jBlock e r ⟨h,d⟩
    · have :=dropB e l u h
      obtain ⟨f,q⟩:=p.higher e l r
      obtain ⟨i,s,g⟩:=f.hasFirst e q (by omega) d
      have := (recur h l s g).mp d;omega
    have :=dropT e l u h
    have := (recur h (by omega) (v.stay e (by omega) (by omega)) o).mp d;omega

#print axioms Rest.value
end
end EvenG.LastFront.Reef
