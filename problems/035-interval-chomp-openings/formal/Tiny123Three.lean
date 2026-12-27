import Tiny123Moves
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

theorem starters (s : Size a r) : Local a r := by
  rintro P ⟨f,safe,hold⟩ x p h
  have :=s.low;have :=s.row
  by_cases d : x<a
  · exact f.base s p d
  by_cases top : x=2*a
  · refine ⟨1,⟨(f 1 (by omega)).mpr (by omega),by unfold D;omega⟩,star s ?_⟩
    intro z;unfold duo cut D;rw [f.form s z];omega
  by_cases low : x=a
  · subst x
    exact ⟨a+2,⟨(f _ (by omega)).mpr (by omega),by unfold D;omega⟩,
      f.main s (by omega) (by omega) (by intro e;omega)⟩
  by_cases b : x=a+1
  · refine ⟨2*a-2,⟨(f _ (by omega)).mpr (by omega),by unfold D;omega⟩,
      bridge s ?_⟩
    intro z;unfold duo cut D;rw [f.form s z];omega
  by_cases danger : 2*a-1=x ∧ P (3*a-2)
  · exact f.exception s danger.1 danger.2 safe hold
  have g:=f.main s (by omega : a+2≤x) (by omega) (fun e p=>danger ⟨e.symm,p⟩)
  rw [Interval.swapped] at g
  exact ⟨a,⟨(f _ (by omega)).mpr (by omega),by unfold D;omega⟩,g⟩

def first (a : Nat) := fun x=> x<a-2 ∨ a≤x

theorem firstBlock (h : 10≤a) (e : a%2=0) : Calm a (first a) := by
  have t : Size a a := ⟨h,e,.inl rfl⟩
  have s : Size a (a-2) := ⟨h,e,.inr rfl⟩
  refine layer s (starters s) (fun _ _=>Iff.rfl) (fun _=>.inr (by omega)) ?_
  have q : High a (first a) = allPts := by
    funext z;apply propext;exact iff_of_true (.inr (by omega)) trivial
  rw [q]
  exact infinite t (starters t)

theorem shift (a : Nat) : Gate a 3 off a allPts off (fun P=>∀ x,P x → a≤x) where
  step _ g _ _ _ := fun _ p=>g _ p.1
  test P g := by
    refine ⟨?_,fun e=>False.elim e⟩
    rintro (e|⟨x,n,p,_⟩)
    · exact e
    have :=g _ p
    exact False.elim (n ⟨x-a,trivial,by omega⟩)

theorem three (h : 10≤a) (e : a%2=0) (x : Nat) : ¬ JournalSix.opening a 3 x := by
  have r : Region a 3 := by unfold Region;omega
  have b t : Physical.Board a 3 t ↔ (a≤t ∧ t+3≤2*a) ∨ 2*a≤t := by
    unfold Physical.Board;rw [←Physical.monoid r.2.1,member r];omega
  have g : slide a allPts (Physical.Board a 3) = first a := by
    funext z;apply propext
    unfold slide first allPts;rw [b,true_and];omega
  rw [physicalOpen r,(shift a).moves (by intro z p;rw [b] at p;omega) id,g]
  rintro ⟨t,_,v⟩
  exact (recursion.mp (firstBlock h e).loss).2 ⟨t,v⟩

#print axioms three
end
end Interval.Tiny

