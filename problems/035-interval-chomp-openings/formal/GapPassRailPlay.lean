import GapPassRailUpper
import CoastPassUniversal
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Rail

theorem strong (s : Bounds a c k n) (p : Form a c n i j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t : count P (6*a) using Nat.strongRecOn generalizing P j with
  | ind v ih =>
    have :=p.idx
    have go {x y j'} (l:P x) (d:¬D a c x y) (w:P y) (q:Form a c n i j' (duo a c P x y)) :
        Answer a c P x y := by
      have :=(p.hi x l).1
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) l
        (fun p=>p.1.2 (.inl rfl)) (6*a) (by omega)
      exact ⟨l,⟨w,d⟩,ih _ (t ▸ dec) q rfl⟩
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,d⟩
    by_cases q:x≤3*a
    · exact Narrow.allLow s p.f ((p.q 0 (by omega)).mpr (by omega))
        ((p.q 1 (by omega)).mpr (by omega)) ((p.q (k-1) (by omega)).mpr (by omega)) x q ⟨l,d⟩
    by_cases h:x=3*a+1
    · subst x;exact ((Form.right (y:=a) s p (by omega) (by omega)).flip (by unfold D;omega)).reject ⟨l,d⟩
    by_cases w:x≤4*a
    · obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
      have u:=(p.q z (by omega)).mp l
      by_cases t:n<z
      · exact (Form.right s p t (by omega)).reject ⟨l,d⟩
      by_cases v:j=0 → z=2
      · exact (Form.fall s p (by omega) (by omega) l v).reject ⟨l,d⟩
      exact (go l (by unfold D;omega) ((p.q 2 (by omega)).mpr (by omega))
        (Form.slide s p (by omega) (by omega) (by omega) l)).reject ⟨l,d⟩
    have top:=(p.hi x l).1
    by_cases m:x=4*a+1
    · subst x;exact (Form.last s p).reject ⟨l,d⟩
    by_cases c':x=5*a
    · subst x;exact ((Form.last s p).flip (by unfold D;omega)).reject ⟨l,d⟩
    by_cases u:x=5*a+1
    · subst x
      obtain ⟨z,g,t,r⟩ : ∃ z,2≤z ∧ z<n ∧ (j=0 → z=2) ∧ P (3*a+z) := by
        by_cases o:j=0
        · exact ⟨2,by omega,by omega,by omega,(p.q _ (by omega)).mpr (by omega)⟩
        obtain ⟨z,g,t,h⟩:∃ z, 3≤z ∧ z<n ∧ z≠i ∧ z≠j:=
          ⟨if j=3 then 5 else 3,by split <;> omega⟩
        exact ⟨z,by omega,t,by omega,(p.q _ (by omega)).mpr (by omega)⟩
      exact ((Form.fall s p g t r.2 r.1).flip (by unfold D;omega)).reject ⟨l,d⟩
    rcases top with upper|upper
    · obtain ⟨y,w,d',q⟩:=Form.upperPair s p (by omega) upper l
      exact (go l d' w q).reject ⟨l,d⟩
    obtain ⟨y,w,d',q⟩:=Form.highPair s p (by omega) upper.2 l
    exact (go l d' w q).reject ⟨l,d⟩
#print axioms strong
end Rail
end
end Screen.Coast.GapPass
