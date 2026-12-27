import GYQuiet
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- On the left, the last deletion changes only odd prefixes to even.
    On the right, use the first point and the corresponding suffixes. -/
theorem Stage.select (f : Stage a c r d P) (g : F a c r d m s)
    (o : bs a P 0 a%2=1) :
    ∃ j, j<a ∧ T a P j ∧ cs a (cut a c P (a+j)) 0 a=0 ∧
      left a (cut a c P (a+j)) (m-1)%2=0 ∧
      (∀ i, i≤m-1 → j<i → left a (cut a c P (a+j)) i%2=0) ∧
      (∀ i, r+i≤j → right a r (cut a c P (a+j)) i%2=0) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have n (h : ¬T a P (m-1)) (j : Nat) : cs a (cut a c P (a+j)) 0 a=0 := by
    apply pop0
    intro y l b v; exact h (f.anchor g (by omega) v.1 (by omega) (by omega)).1
  by_cases v : left a P (m-1)%2=1
  · obtain ⟨j,_,l,p,z⟩ := Gap.popmax (show pop (T a P) 0 (m-1)≠0 by unfold left at v; omega)
    have k (i) (h : i≤m-1) (u : j<i) : left a (cut a c P (a+j)) i%2=0 := by
      have e : left a P (m-1)=left a P i := by
        unfold left
        rw [Gap.add _ (j:=i) (by omega) h,pop0 (l:=i) (fun _ g b=>z _ (by omega) b),Nat.add_zero]
      have t : left a (cut a c P (a+j)) i+1=left a P i :=
        popDrop (Nat.zero_le _) u p (fun _ _ b=>topMove (by omega) (by omega))
      omega
    refine ⟨j,by omega,p,?_,k _ (by omega) l,k,by intro; omega⟩
    by_cases y : j=m-2
    · exact f.noC g (by omega) (by omega)
    apply pop0
    intro i _ _ t
    exact z (m-2) (by omega) (by omega) (f.anchor g (by omega) t.1 (by omega) (by omega)).1
  have k (j) (l : m-1≤j) (u : j<a) :
      left a (cut a c P (a+j)) (m-1)%2=0 := by
    rw [leftSame u (by omega) (by omega)]; omega
  by_cases p : T a P (m-1)
  · exact ⟨m-1,by omega,p,f.noC g (by omega) (by omega),k _ (by omega) (by omega),
      by intro; omega,by intro; omega⟩
  by_cases mid : pop (T a P) (m-1) r≠0
  · obtain ⟨j,l,b,t⟩ := popPoint mid
    exact ⟨j,by omega,t,n p _,k _ l (by omega),by intro; omega,by intro; omega⟩
  have u : high a r P%2=1 := by
    rw [splitB g.toFrame] at o
    unfold low at o; rw [Gap.add _ (j:=m-1) (by omega) (by omega)] at o
    unfold left at v; omega
  obtain ⟨j,l,b,t,e⟩ := popMin (show pop (T a P) r a≠0 by unfold high at u; omega)
  refine ⟨j,b,t,n p _,k _ (by omega) b,by intro; omega,?_⟩
  intro i h
  have w : high a r P=right a r P i := by
    unfold right high
    rw [Gap.add _ (j:=r+i) (by omega) (by omega),pop0 (r:=r+i)
      (fun _ q v=>e _ q (by omega)),Nat.zero_add]
  have y : right a r (cut a c P (a+j)) i+1=right a r P i :=
    popDrop h b t (fun _ _ u=>topMove b u)
  omega

end
end EvenG
