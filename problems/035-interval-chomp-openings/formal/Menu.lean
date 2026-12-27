import OddTotal
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


variable {x y : Nat}

def hi (a c : Nat) :=
  if 2*c≤a+1 then 2*a else (1+a/(a-c))*a
def lo (a c : Nat) :=
  if 2*c≤a+1 then 3*a else (1+a/(a-c)%2)*(a+(a-c))-1

theorem generatorAnswer (hc : 0<c) (lt : c<a) (oa : a%2=1) (oc : c%2=1)
    (p : i%2=1) (v : i+c≤a) :
    Answer a c (a+i) (hi a c) ∨ Answer a c (a+i) (lo a c) := by
  by_cases b : 2*c≤a+1
  · have r : Region a c := ⟨hc,lt,b⟩
    have ans (y : Nat) (e : 0<y)
        (f : first a c i y ∧ Wins a c .B (cut a c (first a c i) y)) :
        Answer a c (a+i) y := by
      unfold Answer; rw [del r,del r]; exact ⟨e,f⟩
    by_cases l : c≤i
    · left;rw [hi,ite_eq_left b]
      exact ans _ (by omega) (wide r oa oc (by omega) p l)
    right; rw [lo,ite_eq_left b]
    exact ans _ (by omega) (narrow r oa oc (by omega) p (by omega))
  have s := setupOdd hc lt oa oc (by omega) p v
  by_cases l : a%(a-c)≤i
  · left;rw [hi,ite_eq_right b]
    simpa only [num,offset,Bool.false_eq_true,↓reduceIte,Nat.sub_self,Nat.add_zero] using s.lowerTip l
  right
  have w : Answer a c (a+i) (num a (a-c) i ⟨true,a/(a-c)%2,a-c-i-1⟩) := by
    by_cases e : a/(a-c)%2=0
    · exact s.evenLevel (by omega) e
    exact s.oddLevel (by omega) (by omega)
  have g := s.three (by omega)
  suffices e : lo a c=num a (a-c) i ⟨true,a/(a-c)%2,a-c-i-1⟩ by rwa [e]
  rw [lo,ite_eq_right b,Nat.mul_add]
  unfold num offset
  simp only [↓reduceIte,Nat.add_mul,Nat.one_mul]
  omega

theorem higher (hc : 0<c) (lt : c<a) (oa : a%2=1) (oc : c%2=1)
    (p : S a c x) (b : 2*a≤x) : Answer a c x a ∨ Answer a c x (a+(a-c)) := by
  have win (g : Nat) (p : a≤g) (q : g+c≤2*a) (r : g%2=1) : opening a c g :=
    (entire hc lt oa oc _).mpr ⟨p,q,r⟩
  obtain ⟨n,j,rfl,t⟩ := repr p
  cases n with
  | zero => simp at t; omega
  | succ n =>
    rw [Nat.succ_mul] at t
    rw [Nat.succ_mul n a] at b ⊢
    have e : 1≤n := by
      apply Nat.le_of_not_gt;intro z
      rw [show n=0 by omega,Nat.zero_mul] at t b;omega
    have m := Nat.mul_le_mul_right (a-c) e
    rw [Nat.one_mul] at m
    by_cases d : j≤n*(a-c)
    · exact .inl (returnTo (win a (by omega) (by omega) oa) (by omega)
        ⟨_,rowS lt _ _ d,by omega⟩)
    exact .inr (returnTo (win _ (by omega) (by omega) (by omega)) (by omega)
      ⟨_,rowS lt n (j-(a-c)) (by omega),by omega⟩)

theorem menu (hc : 0<c) (lt : c<a) (oa : a%2=1) (oc : c%2=1)
    (p : 0<x ∧ S a c x) (bad : ¬opening a c x) :
    ∃ y, (y=a ∨ y=2*a-c ∨ y=hi a c ∨ y=lo a c) ∧ Answer a c x y := by
  by_cases b : 2*a≤x
  · rcases higher hc lt oa oc p.2 b with w|w
    · exact ⟨_,.inl rfl,w⟩
    exact ⟨_,.inr (.inl (by omega)),w⟩
  have z := p.1; have := Fixed.small p.2
  rw [entire hc lt oa oc] at bad
  have w := generatorAnswer (i:=x-a) hc lt oa oc (by omega) (by omega)
  rw [show a+(x-a)=x by omega] at w
  rcases w with w|w
  · exact ⟨_,by omega,w⟩
  exact ⟨_,by omega,w⟩

#print axioms menu

end
end Twins
