import TinyEightRegular
namespace Interval.Eight.Regular
variable {a g j : Nat} {P : Board}

theorem dual (lo:31≤a) (o:a%2=1) (b:Base a g j P)
    (cap:∀ x,P x → x<a+j ∨ 2*a+(j-7)≤x ∧ x<2*a+j) (r:rich a P)
    (q:P (a+6) ∧ P (a+7)) :
    Loss a 8 (mark a g) P ↔ pop P a (a+j)%2=0 ∧ pop P (2*a+(j-7)) (2*a+j)%2=0 := by
  constructor
  · intro u
    have bad:=(recursion.mp u).2
    have hg:=b.mode
    have jl:=b.start
    have ju:=b.stop
    have e:pop P a (a+j)%2=0:=by
      apply Classical.byContradiction
      intro v
      let Q:=cut a 8 P (a+6)
      have d:=popDrop (Q:=Q) (show a≤a+6 by omega) (show a+6<a+j by omega)
        q.1 (by intro x l t;unfold Q;rw [cut];apply and_congr_right;intro _;unfold D;omega)
      have top:∀ x,Q x→x<a+j:=by
        intro x p
        have :=cap x p.1
        unfold Q cut D at p
        omega
      apply bad
      refine ⟨_,q.1,lower lo o (P:=Q) (j:=j)
        ⟨⟨⟨hg,jl,ju,?_⟩,fun x p=>Or.inl (top x p),by omega⟩,?_⟩ top⟩
      · intro i l
        unfold Q;rw [cut,b.row _ l];apply and_iff_left;unfold D;omega
      exact fun i l=>⟨r i l,by unfold D;omega⟩
    refine ⟨e,?_⟩
    apply Classical.byContradiction;intro v
    obtain ⟨x,l,h,p⟩:=popPoint (show pop P (2*a+(j-7)) (2*a+j)≠0 by omega)
    let Q:=cut a 8 P x
    have d:=popDrop (Q:=Q) l h p (by
      intro x l t;unfold Q;rw [cut];apply and_congr_right;intro _;unfold D;omega)
    have low:∀ i,i<a+j→(Q i ↔ P i):=by
      intro i h;unfold Q;rw [cut];apply and_iff_left;unfold D;omega
    apply bad
    refine ⟨_,p,losing lo o (P:=Q) (j:=j) ⟨⟨⟨⟨hg,jl,ju,?_⟩,fun t h=>cap t h.1,?_⟩,?_⟩,?_,by omega⟩⟩
    · intro i t;rw [low i (by omega),b.row i t]
    · rw [popEq (fun i _ z=>low i z)];exact e
    · exact fun i t=>(low _ (by omega)).mpr (r i t)
    exact ⟨(low _ (by omega)).mpr q.1,(low _ (by omega)).mpr q.2⟩
  exact fun h=>losing lo o ⟨⟨⟨b,cap,h.1⟩,r⟩,q,h.2⟩

theorem counts (lo:31≤a) (o:a%2=1) (hg:g=3 ∨ g=4)
    (full:∀ x,x<a+8→P x) (l:14≤j) (h:j≤a-g) :
    goodAt a 8 (mark a g) P j ↔
    pop P a (a+j)%2=0 ∧ pop P (2*a+(j-7)) (2*a+j)%2=0 := by
  let Q:=cut a 8 P j
  have b:Base a g j Q:=by
    refine ⟨hg,l,h,?_⟩
    intro x t;unfold Q;rw [cut,and_iff_right (full x (by omega))];unfold D;omega
  have cap:∀ x,Q x → x<a+j ∨ 2*a+(j-7)≤x ∧ x<2*a+j:=by
    intro x q;unfold Q cut D at q;omega
  have r:∀ x,a≤x → x<a+8 → Q x:=fun x y z=>⟨full _ z,by unfold D;omega⟩
  have e:=dual lo o b cap (fun i z=>r _ (by omega) (by omega))
    ⟨r _ (by omega) (by omega),r _ (by omega) (by omega)⟩
  have u:pop Q a (a+j)=pop P a (a+j):=by
    apply popEq;intro i s t;apply and_iff_left;unfold D;omega
  have v:pop Q (2*a+(j-7)) (2*a+j)=pop P (2*a+(j-7)) (2*a+j):=by
    apply popEq;intro i s t;apply and_iff_left;unfold D;omega
  rw [u,v] at e
  exact (and_iff_right (full _ (by omega))).trans e

end Interval.Eight.Regular
namespace Interval.Eight
variable {a j : Nat} {P : Board}
theorem Head.regular (lo:31≤a) (o:a%2=1)
    (full:∀ x,x<a+8→P x) (l:14≤j) (h:j≤a-3) :
    goodAt a 8 (Head.trigger a) P j ↔
    pop P a (a+j)%2=0 ∧ pop P (2*a+(j-7)) (2*a+j)%2=0 :=
  Regular.counts lo o (Or.inl rfl) full l h

theorem Next.regular (lo:31≤a) (o:a%2=1)
    (full:∀ x,x<a+8→P x) (l:14≤j) (h:j≤a-4) :
    goodAt a 8 (Next.gTrig a) P j ↔
    pop P a (a+j)%2=0 ∧ pop P (2*a+(j-7)) (2*a+j)%2=0 :=
  Regular.counts lo o (Or.inr rfl) full l h

#print axioms Head.regular
#print axioms Next.regular
end Interval.Eight
