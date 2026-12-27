import TinyEightLowLateSolve
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l :Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000


theorem evenY (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (u:∀x,x<2*a-g→P x) (v:∀i,7≤i→i<a-(2*g-3)→P (2*a+i))
    (l:a-g-7≤y) (h:y<a-g) (_e:y%2=0) :
    ¬goodAt a 8 (Regular.mark a g) P (a+y) := by
  intro w
  let Q:=cut a 8 P (a+y)
  have full:∀ x,x<a+8→Q x:=fun x b=>⟨u x (by omega),by unfold D;omega⟩
  apply (recursion.mp w.2).2
  refine ⟨y+1,(Regular.counts lo o hg full (by omega) (by omega)).mpr ⟨?_,?_⟩⟩
  · rw [Nat.add_succ,pop,ite_eq_left (by omega),bit0 (by intro d;exact d.2 (.inl rfl)),
      popfull (fun x b t=>⟨u _ (by omega),by unfold D;omega⟩)]
    omega
  rw [show 2*a+(y+1)=2*a+y+1 by omega,pop,ite_eq_left (by omega),
    bit0 (by intro d;exact d.2 (by unfold D;omega))]
  have q:∀ z,2*a+(y+1-7)≤z→z<2*a+y→Q z:=by
    intro z left right
    have p:=v (z-2*a) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at p
    exact ⟨p,by unfold D;omega⟩
  rw [popfull q]
  omega

theorem shapeAfter (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (f:Front a 8 allPts 0 P)
    (u:∀x,x<2*a-g→P x) (v:∀i,7≤i→i<a-(2*g-3)→P (2*a+i))
    (l:a-g-7≤y) (h:y<a-g) (e:y%2=1) :
    Shape a g (a-y) y (cut a 8 P (a+y)) := by
  refine ⟨lo,o,⟨hg,by omega,by omega,by omega⟩,by omega,f.cutAt (Nat.zero_le _),?_,?_,?_,?_⟩
  · intro x r;rw [cut,and_iff_right (u _ (by omega))];unfold D;omega
  · exact fun i b r=>⟨v i b (by omega),by unfold D;omega⟩
  · exact fun _=>⟨v _ (by omega) (by omega),by unfold D;omega⟩
  intro z p
  have:=p.2;unfold D at this;omega

theorem boardAfter (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (l:a-g-7≤y) (h:y<a-g) (e:y%2=1) :
    word a y (cut a 8 P (a+y)) = if a-y=4 then
      (if (word a y P).testBit 1 then word a y P-2 else word a y P)
      else word a y P := by
  obtain ⟨d,r⟩:=readWord P a y
  obtain ⟨v,s⟩:=readWord (cut a 8 P (a+y)) a y
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases q:i<20
  · rw [s i q,cut]
    split
    · rw [show (if (word a y P).testBit 1 then word a y P-2 else word a y P).testBit i ↔
          (word a y P).testBit i ∧ i≠1 from Cube.swap ..,r i q]
      apply and_congr_right;intro _
      unfold point D
      split <;> first|omega|split <;> omega
    rw [r i q];apply and_iff_left
    unfold point D
    split <;> first|omega|split <;>omega
  have upper:(if a-y=4 then (if (word a y P).testBit 1 then word a y P-2 else word a y P)
      else word a y P)<2^20:=by split <;>first|omega|split <;>omega
  exact iff_of_false (Rock.V.below v (by omega)) (Rock.V.below upper (by omega))

/-- All seven late offsets. For odd y, the twenty bits inspect the final five U
positions, V[0,7), V at y−1 and W[y−7,y), on the unmodified physical board. -/
theorem late (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (s:Roof.Basic a g)
    (f:Front a 8 allPts 0 P) (u:∀x,x<2*a-g→P x) (v:∀i,7≤i→i<a-(2*g-3)→P (2*a+i))
    (l:a-g-7≤y) (h:y<a-g) :
    goodAt a 8 (Regular.mark a g) P (a+y) ↔
      y%2=1 ∧ (table g (a-y)).testBit (word a y P) := by
  by_cases e:y%2=1
  · obtain ⟨d,r⟩:=readWord (cut a 8 P (a+y)) a y
    have step:Scene a g (a-y) y (cut a 8 P (a+y)) (word a y (cut a 8 P (a+y))) :=
      ⟨shapeAfter lo o hg f u v l h e,d,r⟩
    rw [goodAt,and_iff_right (u _ (by omega)),step.solve s,and_iff_right e,
      boardAfter lo o hg l h e,table]
    split
    · rw [dup_ok (by decide) (readWord P a y).1]
    rfl
  exact iff_of_false (evenY lo o hg u v l h (by omega)) (fun q=>e q.1)
#print axioms late

end
end Interval.Eight.Sunset

