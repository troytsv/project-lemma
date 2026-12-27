module

public import Lemma034.Clearing

@[expose] public section

/- Each cut removes a layer of atomic survivors, including the possible axis point. -/

namespace Chomp.Fan
open Numbers Series Exchange Box

variable {S U V : Pool} {m b x y z a d j f n k N : Nat}

theorem Over.split (a : Atom S b)
    (q : Down S U N) (u : Over S U b) :
    num N (safe U)=num N (low S U)+num N (safe (peel S U b)) := by
  have atoms : num N (fun i => safe U i ∧ Atom S i) = num N (low S U) := by
    apply counted
    exact fun _ _ => ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,h.1.1.2⟩,h.1⟩⟩
  have up : num N (fun i => safe U i ∧ ¬Atom S i) = num N (safe (peel S U b)) := by
    apply Nat.le_antisymm
    · apply Box.inject (fun i j => i=b+j)
      · rintro i p ⟨c,e⟩
        obtain ⟨j,r,rfl⟩ := u _ c e
        exact ⟨j,by omega,⟨⟨r,c.1⟩,by rintro rfl;exact e (by simpa)⟩,rfl⟩
      · intro j _ _ i _ _ ei k _ _ ek
        omega
    apply Box.inject (fun i j => j=b+i)
    · intro i _ p
      exact ⟨_,q.bd p.1.2,high a p,rfl⟩
    · intro j _ _ i _ _ ei k _ _ ek
      omega
  exact ((splitNum N (safe U) (Atom S)).symm.trans (by rw [atoms,up]))

end Chomp.Fan
