import TinyEightShelfReads
namespace Interval.Eight.Shelf
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
namespace BoardAt
variable (d:BoardAt a g P)
include d

theorem light {Q:Board} (p:Q 8) (z:Cube.View a Q m) :
    Regular.mark a g Q ↔ Regular.light g m := by
  have l:=d.lo
  have h:=d.mode
  unfold Regular.mark Regular.light
  rcases h with rfl|rfl
  · have f:Cube.west a Q≠0:=by
      have q:=popDrop (Q:=fun i=>Q i ∧ i≠8) (by omega:6≤8)
        (by omega:8<a-15) p (fun _ _ _=>Iff.rfl)
      unfold Cube.west;omega
    rw [ite_eq_left rfl,ite_eq_left rfl,←Cube.Head.mark_ok l z];simp [f]
  have f:pop Q 6 (a-16)≠0:=by
    have q:=popDrop (Q:=fun i=>Q i ∧ i≠8) (by omega:6≤8)
      (by omega:8<a-16) p (fun _ _ _=>Iff.rfl);omega
  rw [ite_eq_right (by decide),ite_eq_right (by decide),Next.gTrig_read z]
  simp [f]

theorem view : Cube.View a P (2^19-1) := by
  have:=d.lo;have:=d.mode
  refine ⟨by decide,?_⟩
  intro i h
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true h]
  exact iff_of_true rfl (d.full _ (by unfold Cube.cell;split <;>omega))

theorem dark : ¬Regular.mark a g P := by
  have:=d.lo;have h:=d.mode
  rw [d.light (d.full 8 (by omega)) d.view]
  rcases h with rfl|rfl <;>decide +kernel

theorem omitEdge (l:a-g<x) (u:x<a-1) : ¬goodAt a 8 (Regular.mark a g) P x := by
  intro p
  have:=d.lo;have h:=d.mode
  let i:=x-(a-13)
  have t:i<19:=by unfold i;omega
  have q:(2^19-1:Nat).testBit i:=by rw [Nat.testBit_two_pow_sub_one];simp [t]
  have w:=d.view.hit d.lo t q
  rw [show Cube.cell a i=x by unfold Cube.cell i;split <;>omega] at w
  have e:cut a 8 P x 8:=⟨d.full _ (by omega),by unfold D;omega⟩
  apply (recursion.mp p.2).1
  rw [d.light e w]
  have k:(g=3 ∧ i=11) ∨ (g=4 ∧ (i=10 ∨ i=11)):=by unfold i;omega
  generalize i=j at k ⊢
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> decide +kernel

theorem fullEight : ∀ i,i<a+14→P i := by
  have:=d.lo;have:=d.mode
  exact fun i h=>d.full _ (by omega)

theorem earlyT (l:i<6) :
    goodAt a 8 (Regular.mark a g) P i ↔ first g (left a P) i := by
  have h:=d.mode
  rw [goodAt,and_iff_right (d.fullEight i (by omega)),←firstBit l]
  rcases h with rfl|rfl
  · exact Head.frontPass d.lo d.odd d.fullEight d.front _ l
  exact Next.frontPass d.lo d.odd d.fullEight d.front _ l

theorem nearT (l:6≤i) (r:i<14) :
    goodAt a 8 (Regular.mark a g) P i ↔ next (left a P) i := by
  have h:=d.mode;have:=d.lo
  have q:∀ j,7≤j→j<14→P (2*a+j):=fun j u b=>d.high _ u (by omega)
  rw [goodAt,and_iff_right (d.fullEight i (by omega)),←d.nextBit]
  rcases h with rfl|rfl
  · exact Head.beforePass d.lo d.odd d.fullEight d.front q _ l r
  exact Next.beforePass d.lo d.odd d.fullEight d.front q _ l r

theorem endT : goodAt a 8 (Regular.mark a g) P (a-1) ↔ last g (left a P) (right a P) := by
  have h:=d.mode;have:=d.lo
  rw [←d.lastBit]
  rcases h with rfl|rfl
  · exact iff_of_false (Head.lastPass d.lo d.odd d.front d.full d.high) (by omega)
  exact (Next.lastPass d.lo d.odd d.front d.full d.high).trans (and_iff_right rfl).symm

theorem regularT (l:14≤i) (r:i≤a-g) :
    ¬goodAt a 8 (Regular.mark a g) P i := by
  have h:=d.mode;have:=d.lo;have:=d.odd
  rw [Regular.counts d.lo d.odd h (fun j u=>d.fullEight _ (by omega)) l r,
    popfull (fun z _ y=>d.full _ (by omega))]
  rintro ⟨e,p⟩
  have t:i≤a-(2*g-3):=by omega
  have z:=popfull (P:=P) (l:=2*a+(i-7)) (r:=2*a+i) (fun x u v=>by
    rw [show x=2*a+(x-2*a) by omega];exact d.high _ (by omega) (by omega))
  change pop P (2*a+(i-7)) (2*a+i)%2=0 at p
  rw [z] at p;omega

end BoardAt
end
end Interval.Eight.Shelf
