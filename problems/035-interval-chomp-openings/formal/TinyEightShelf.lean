import TinyEightShelfRow
namespace Interval.Eight.Shelf
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}

theorem BoardAt.before (d:BoardAt a g P) (h:Final a g) :
    (Regular.mark a g P ∨ ∃ x,x<base a g ∧ goodAt a 8 (Regular.mark a g) P x) ↔
      trigger a g (slide (base a g) (field a g) P) := by
  rw [trigger,←d.render,scanEq,or_iff_right d.dark]
  have lo:=d.lo;have o:=d.odd;have hg:=d.mode
  have E:∀ y,y=1 ∨ y=3 ∨ y=5 →
      (goodAt a 8 (Regular.mark a g) P (a+y) ↔ early g (left a P) (right a P) y) := by
    intro y k;rw [Roof.lowPass lo o hg d.front d.full d.high k,d.earlyBit k]
  have L:∀ b,(b=4 ∨ b=6 ∨ b=8 ∨ b=10) → g<b →
      (goodAt a 8 (Regular.mark a g) P (a+(a-b)) ↔ late g (left a P) (right a P) (peak a P) b) := by
    intro b k z
    rw [h.last d (by omega) (by omega),d.lateBit k,show a-(a-b)=b by omega,and_iff_right (by omega)]
    rfl
  unfold base
  constructor
  · rintro ⟨x,l,v⟩
    by_cases j:x<6
    · exact .inl (.inl (.inl (.inl ⟨_,j,(d.earlyT j).mp v⟩)))
    by_cases k:x<14
    · exact .inl (.inl (.inl (.inr ⟨_,by omega,k,(d.nearT (by omega) k).mp v⟩)))
    by_cases u:x<a
    · have t:x=a-1:=by
        apply Classical.byContradiction;intro ne
        by_cases s:x≤a-g
        · exact d.regularT (by omega) s v
        exact d.omitEdge (by omega) (by omega) v
      rw [t] at v;exact .inl (.inl (.inr (d.endT.mp v)))
    let i:=x-a
    rw [show x=a+i by unfold i;omega] at v
    have l':i<a-g:=by unfold i;omega
    by_cases q:i=1 ∨ i=3 ∨ i=5
    · exact .inl (.inr ⟨_,q,(E i q).mp v⟩)
    have n:a-g-7≤i:=by apply Classical.byContradiction;intro y;exact h.mid d (by omega) v
    have oi:=((h.last d n l').mp v).1
    have B:a-i=4 ∨ a-i=6 ∨ a-i=8 ∨ a-i=10:=by omega
    refine .inr ⟨_,B,by omega,(L _ B (by omega)).mp ?_⟩
    rwa [show a-(a-i)=i by omega]
  rintro ((((⟨i,q,v⟩|⟨i,q,k,v⟩)|v)|⟨i,q,v⟩)|⟨b,q,j,v⟩)
  · exact ⟨i,by omega,(d.earlyT q).mpr v⟩
  · exact ⟨i,by omega,(d.nearT q k).mpr v⟩
  · exact ⟨a-1,by omega,d.endT.mpr v⟩
  · exact ⟨a+i,by omega,(E i q).mpr v⟩
  exact ⟨a+(a-b),by omega,(L _ q j).mpr v⟩

theorem atFrozen (lo:31≤a) (o:a%2=1) (hg:g=3 ∨ g=4)
    (h:Frozen a 8 allPts (base a g) (field a g) P) : BoardAt a g P := by
  refine ⟨lo,o,hg,⟨h.1.1,fun _ l=>by omega,h.1.2.2⟩,fun x u=>h.1.2.1 x u trivial,?_⟩
  intro i b v
  apply h.2 _ trivial
  rintro ⟨j,t,e⟩;unfold field hole rest at t;unfold base at e;omega

theorem localLaw (lo:31≤a) (o:a%2=1) (hg:g=3 ∨ g=4) (h:Final a g) :
    Local a 8 (Regular.mark a g) allPts (base a g) (field a g) (trigger a g) where
  below _ v := (atFrozen lo o hg v).before h
  strip := by
    intro P F i n p
    have d:=atFrozen lo o hg F
    unfold field hole rest at n
    let j:=i-g
    have l:7≤j:=by unfold j;omega
    have v:j<a-(2*g-3):=by unfold j;omega
    let k:=max 14 (j+1+(j+1)%2)
    have t:14≤k:=by unfold k;omega
    have e:k%2=0:=by unfold k;omega
    have r:k≤a-(2*g-3):=by unfold k;omega
    have z:j<k:=by unfold k;omega
    have w:k-7≤j:=by unfold k;omega
    rw [show base a g+i=2*a+j by unfold base j;omega] at p ⊢
    refine .inr ⟨k,by unfold base;omega,?_⟩
    have m:∀ x,x<a+k→cut a 8 P (2*a+j) x:=fun x u=>⟨d.full x (by omega),by unfold D;omega⟩
    rw [Regular.counts lo o hg (fun x u=>m x (by omega)) t (by omega),
      popfull (fun x _ u=>m x u)]
    refine ⟨by omega,?_⟩
    have q:=popDrop (Q:=cut a 8 P (2*a+j)) (l:=2*a+(k-7)) (r:=2*a+k)
      (by omega) (by omega) p (fun x u y=>by unfold cut D;apply and_congr_right;intro _;omega)
    rw [popfull (P:=P) (fun x u y=>by
      rw [show x=2*a+(x-2*a) by omega];exact d.high _ (by omega) (by omega))] at q
    omega
#print axioms localLaw
end
end Interval.Eight.Shelf
