import NearLineMiddleFringeFlexArcLoss
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem arcEntry (s:Size a c) (f:Frame a c P) (n:1≤r) (v:r≤t)
    (j:r=t ∨ r%2=1) (d:t<c-2) (e:t%2=0)
    (b:∀ i,i<a → (P (a+i) ↔ i≠r ∧ i≠t))
    (h:∀ z,2*a≤z → z<2*a+k a c → (P z ↔ z<2*a+r))
    (far:∀ z,2*a+k a c≤z → z<3*a → P z → 2*a+k a c+t≤z ∧ z<3*a-1)
    (roof:∀ z,P z → z<3*a+r)
    (ev:F a c P%2=0)
    (mode:t=r+1 ∧ u=r ∨ t≠r+1 ∧ u+2≤r ∧ r≤u+3 ∧ P (3*a+u))
    (endD:∀ z,3*a+u<z → ¬P z)
    (run:Run P (3*a) (3*a+u)) : Arc a c r u P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=trimF a c P
  have g:Frame a c Q:=by
    refine ⟨⟨fun y p=>f.field.1 _ p.1,by intros;omega,?_⟩,fun x l p=>⟨f.base _ l p,.inl (by omega)⟩⟩
    intro y p x h d
    refine ⟨f.field.2.2 _ p.1 _ h d,?_⟩
    have :=roof _ p.1;have :=p.2;unfold D at d;omega
  have eq:∀ i,i<a → (Q (a+i) ↔ i≠r ∧ i≠t):=fun i l=>(trimLo (by omega)).trans (b i l)
  have full:∀ z,a+(c-3)≤z → z<2*a → P z:=by
    intro z l v
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    exact (b _ (by omega)).mpr (by omega)
  have balance:∀ i,i≤c-3 → (i=c-3 ∨ ¬Q (a+i)) → U a Q i%2=r%2:=by
    intro i l m
    have g:i=c-3 ∨ i=r ∨ i=t:=by
      rw [eq _ (by omega)] at m;omega
    have count:U a Q r=r:=by
      unfold U;rw [popfull (by intro z j d;obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le j
                               exact (eq _ (by omega)).mpr (by omega))];omega
    by_cases k:i=r
    · rw [k,count]
    have q: U a Q i + (if r<t ∧ t<i then 2 else 1)=i:=by
      by_cases a':r<t ∧ t<i
      · rw [ite_eq_left a']
        have m:=duoCount (P:=fun _=>True) (a:=a) (x:=a+r) (y:=a+t) (l:=a) (r:=a+i)
          trivial trivial (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
        rw [popEq (Q:=Q) (by
          intro z l v;obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le l
          rw [duoBefore (by omega) (by omega),eq _ (by omega), true_and];omega),
          popfull (P:=fun _=>True) (fun _ _ _=>trivial)] at m
        unfold U;omega
      rw [ite_eq_right a']
      have m:=popDrop (P:=fun _=>True) (Q:=Q) (l:=a) (r:=a+i) (x:=a+r) (by omega) (by omega)
        trivial (by intro z l v;obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le l
                    rw [eq _ (by omega), true_and];omega)
      rw [popfull (P:=fun _=>True) (fun _ _ _=>trivial)] at m
      unfold U;omega
    split at q <;> omega
  refine ⟨f,⟨⟨g,n,by omega,.inl (fun _ i v=>(eq _ v).mpr (by omega)),fun _ i=>(eq _ (by omega)).mpr (by omega),
    fun _ p=>by have :=(eq _ (by omega)).mp p;omega,balance,?_,fun _ p=>roof _ p.1⟩,?_,
    fun _ l p=>endD _ l p.1,runEq run (fun _ l _=>trimHi l),?_⟩,by omega,full,?_,ev⟩
  · intro z l v;by_cases d:z<2*a+k a c
    · exact (trimLo d).trans (h _ l d)
    exact iff_of_false (fun p=>by have :=p.2;omega) (by omega)
  · rcases mode with g|m
    · exact .inl g.2
    exact .inr ⟨m.2.1,m.2.2.1,(trimHi (by omega)).mpr m.2.2.2⟩
  · rintro w ⟨l,p,m⟩
    have ub:w≤c-3:=by
      apply Classical.byContradiction;intro h;exact m (c-3) (by omega) (by omega) ((eq _ (by omega)).mpr (by omega))
    have pp:=(eq w (by omega)).mp p
    by_cases o:t=r+1
    · have lo:w≤r+2:=by
        apply Classical.byContradiction;intro h;exact m (r+2) (by omega) (by omega) ((eq _ (by omega)).mpr (by omega))
      omega
    have lo:w≤r+1:=by
      apply Classical.byContradiction;intro h;exact m (r+1) (by omega) (by omega) ((eq _ (by omega)).mpr (by omega))
    omega
  intro z l v p
  have m:=far z l v p
  exact ⟨by omega,m.2,fun i j h=>by rw [b _ (by omega)] at h;omega⟩

end Flex
end
end NearPass.Index
