import TinyEightQuietSpec
namespace Interval.Eight.Regular
set_option maxHeartbeats 1800000
variable {a j x y z g : Nat} {P : Board}

private theorem twoKept (b:Calm a g j P) (u:a≤x) (v:a≤y) (r:z<a+j) :
    duo a 8 P x y z ↔ P z ∧ z≠x ∧ z≠y := by
  have:=b.mode;have:=b.stop
  unfold duo cut D
  grind only

private theorem takeTwo (b:Calm a g j P) (u:a≤x) (v:a≤y)
    (p:P x) (q:P y) (ne:y≠x) (low:brief a (duo a 8 P x y))
    (safe:j=a-3 → duo a 8 P x y (a+2) → duo a 8 P x y (2*a-4) → duo a 8 P x y (a+1)) :
    ∃ y, cut a 8 P x y ∧ Calm a g j (duo a 8 P x y) := by
  have l:=b.start;have r:=b.stop;have m:=b.mode
  have Y : cut a 8 P x y:=⟨q,by have:=b.stopU _ q;unfold D;omega⟩
  refine ⟨y,Y,⟨⟨m,l,r,?_⟩,fun _ h=>b.stopU _ h.1.1,fun h=>b.gone h.1.1,low,?_,safe⟩⟩
  · intro i h;rw [twoKept b u v (by omega),b.row _ h];omega
  have drop (Q:Board) (i:Nat) (e:a≤i) (f:i<a+j) (d:Q i) :
      pop (cut a 8 Q i) a (a+j)+1=pop Q a (a+j) := by
    apply popDrop e f d
    intro n h k;rw [cut];apply and_congr_right;intro;unfold D;omega
  have :=drop _ _ u (b.stopU _ p) p
  have :=drop _ _ v (b.stopU _ q) Y
  have :=b.even
  unfold duo;omega

private theorem lowCount (b:Calm a g j P) :
    (pop P a (a+4)=0 ∨ pop P a (a+4)=2) ∨
    P (a+1) ∧ P (a+2) ∧ P (a+3) ∧ (P (a+4) ∨ P (a+5)) := by
  have z:=pop0 (P:=P) (l:=a) (r:=a) (by intro i h k;omega)
  have L:pop P a (a+4)=bit P (a+1)+bit P (a+2)+bit P (a+3) := by
    rw [pop,pop,pop,pop,z,bit0 b.gone]
    simp
  rw [L]
  rcases b.near with ⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e,f⟩|all
  · simp [bit0 d,bit0 e,bit0 f]
  · simp [bit1 d,bit1 e,bit0 f]
  · simp [bit1 d,bit0 e,bit1 f]
  · simp [bit0 d,bit1 e,bit1 f]
  exact Or.inr all


private theorem takeSmall (b:Calm a g j P) (u:a≤x) (p:P x)
    (c:pop P a (a+4)=0 ∨ pop P a (a+4)=2) :
    ∃ y, cut a 8 P x y ∧ Calm a g j (duo a 8 P x y) := by
  have :=b.start
  by_cases l:x<a+4
  · obtain ⟨y,v,r,q,n⟩:=popOther u l p (by omega)
    have s1:=popDrop (Q:=fun i=>P i ∧ i≠x) u l p (fun _ _ _=>Iff.rfl)
    have s2:=popDrop (Q:=duo a 8 P x y) (P:=fun i=>P i ∧ i≠x) v r ⟨q,n⟩ (by
      intro i h k;rw [twoKept b u v (by omega),and_assoc])
    have none (i:Nat) (h:a≤i) (k:i<a+4) : ¬duo a 8 P x y i:=by
      intro qi
      have:=popDrop (Q:=fun z=>duo a 8 P x y z ∧ z≠i) h k qi (fun _ _ _=>Iff.rfl)
      omega
    exact takeTwo b u v p q n (Or.inl ⟨none _ (by omega) (by omega),
      none _ (by omega) (by omega),none _ (by omega) (by omega)⟩)
      (fun _ qi=>False.elim (none _ (by omega) (by omega) qi))
  have e:=b.even
  rw [Rim.popAdd P (show a≤a+4 by omega) (show a+4≤a+j by omega)] at e
  obtain ⟨y,v,_,q,n⟩:=popOther (show a+4≤x by omega) (b.stopU _ p) p (by omega)
  have eq (i:Nat) (h:i<a+4) : duo a 8 P x y i ↔ P i:=by
    rw [twoKept b u (by omega:a≤y) (by omega),and_iff_left (by omega)]
  refine takeTwo b u (by omega) p q n ?_ ?_
  · have :=b.near
    unfold brief at *
    rw [eq _ (by omega:a+1<a+4),eq _ (by omega:a+2<a+4),eq _ (by omega:a+3<a+4)]
    rcases this with h|h|h|h|⟨d,f,k,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have z:=pop0 (P:=P) (l:=a) (r:=a) (by intro i h k;omega)
    have cc : pop P a (a+4)=3 := by
      rw [pop,pop,pop,pop,z,bit0 b.gone,bit1 d,bit1 f,bit1 k];simp
    omega
  intro z i k
  exact (eq _ (by omega)).mpr (b.guard z i.1.1 k.1.1)

theorem pairAny : Pairing a := by
  intro P g j x b u p
  have := b.start
  rcases lowCount b with h|⟨f1,f2,f3,r⟩
  · exact takeSmall b u p h
  by_cases l:x<a+4
  · have N : x≠a := fun eq=>b.gone (eq ▸ p)
    obtain ⟨y,v,q,w⟩ : ∃ y,a+4≤y ∧ P y ∧ (j=a-3 → P (2*a-4) → y=2*a-4) := by
      by_cases z : j=a-3 ∧ P (2*a-4)
      · exact ⟨2*a-4,by omega,z.2,fun _ _=>rfl⟩
      rcases r with h|h
      · exact ⟨a+4,Nat.le_refl _,h,fun k t=>False.elim (z ⟨k,t⟩)⟩
      exact ⟨a+5,by omega,h,fun k t=>False.elim (z ⟨k,t⟩)⟩
    refine takeTwo b u (by omega) p q (by omega) ?_ ?_
    · have h (i:Nat) (z:i<a+4) : duo a 8 P x y i ↔ P i ∧ i≠x :=by
        rw [twoKept b u (by omega:a≤y) (by omega),and_iff_left (by omega:i≠y)]
      unfold brief
      rw [h _ (by omega:a+1<a+4),h _ (by omega:a+2<a+4),h _ (by omega:a+3<a+4)]
      grind only
    intro z _ a4
    exact False.elim (a4.2 (.inl (w z a4.1.1)))
  refine takeTwo b u (by omega) p f2 (by omega) (Or.inr (Or.inr (Or.inl ?_))) ?_
  · rw [twoKept b u (by omega:a≤a+2) (by omega),twoKept b u (by omega:a≤a+2) (by omega),
        twoKept b u (by omega:a≤a+2) (by omega)]
    exact ⟨⟨f1,by omega,by omega⟩,by omega,⟨f3,by omega,by omega⟩⟩
  intro _ q
  exact False.elim (q.2 (.inl rfl))

#print axioms pairAny
end Interval.Eight.Regular
