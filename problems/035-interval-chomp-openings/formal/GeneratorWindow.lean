import SplitBoard
namespace Gap
open Interval
noncomputable section
variable {a c x y v w t j b : Nat} {P Q : Board}

open JournalSix
variable {i : Nat}

def window (a c : Nat) (P : Board) (i : Nat) :=
  pop P (max (3*a) (3*a+i+1-c)) (3*a+i)

theorem intervalPop {l r b d : Nat} (P Q : Board) (h : l≤b) (k : d≤r)
    (e : ∀ x, l≤x → x<r → (Q x ↔ P x ∧ b≤x ∧ x<d)) :
    pop Q l r=pop P b d := by
  by_cases w : b≤d
  · rw [add Q h (by omega),add Q w k,
        pop0 (l:=l) (r:=b) (P:=Q) (by
          intro z u v p; have := ((e _ u (by omega)).mp p).2; omega),
        pop0 (l:=d) (r:=r) (P:=Q) (by
          intro z u v p; have := ((e _ (by omega) v).mp p).2; omega),
        Nat.zero_add,Nat.add_zero]
    apply popEq; intro z u v
    rw [e _ (by omega) (by omega)]
    exact and_iff_left ⟨u,v⟩
  · rw [pop0 (l:=l) (r:=r) (P:=Q) (by
          intro z u v p; have := ((e _ u v).mp p).2; omega),
        pop0 (l:=b) (r:=d) (P:=P) (by intro z u v; omega)]

theorem contact (r : Region a c) (f : Front a c (Physical.Board a c) (2*a) P)
    (h : i+c≤a) :
    P (a+i) ∧ Shape a c (cut a c P (a+i)) ∧ L a c (cut a c P (a+i))=a-c := by
  have b := r.2.1
  have d := r.1
  have all (z) (l : a≤z) (u : z≤2*a-c) : P z := by
    apply f.2.1 _ (by omega)
    refine ⟨by omega,(Physical.monoid b).mp ((member r z).mpr (by omega))⟩
  have p := all (a+i) (by omega) (by omega)
  have g : Closed a c (cut a c P (a+i)) := by
    refine ⟨fun z w => f.1 _ w.1,?_⟩
    intro y q x t v w
    have e := (physicalD (x:=x) (y:=y) r).mpr ⟨v,w⟩
    exact ⟨f.2.2 _ q.1 _ t e,fun w => q.2 (D.trans w e)⟩
  refine ⟨p,Shape.ofMissing r g (x:=a+i) (by omega) (by omega) (fun u => u.2 (.inl rfl)),?_⟩
  have lt : L a c P=2*a-c+1-a := popfull fun _ u v => all _ u (by omega)
  have k : L a c (cut a c P (a+i))+1=L a c P := by
    apply popDrop (by omega) (by omega) p
    intro z v w; exact and_congr_right fun _ => by unfold D; omega
  omega

theorem counts (r : Region a c) (h : i+c≤a) :
    M a c (cut a c P (a+i))=pop P (2*a) (2*a+i) ∧
    N a c (cut a c P (a+i))=pop P (3*a-c+i+1) (3*a) ∧
    first a (cut a c P (a+i))+Z a c (cut a c P (a+i)) =
      pop P (max (3*a) (3*a+i+1-c)) (3*a+i) := by
  have := r.1
  have := r.2.1
  refine ⟨intervalPop P _ (by omega) (by omega) ?_,intervalPop P _ (by omega) (by omega) ?_,?_⟩
  · intro t u v; exact and_congr_right fun _ => by unfold D; omega
  · intro t u v; exact and_congr_right fun _ => by unfold D; omega
  · have e := intervalPop (l:=3*a) (r:=4*a-c) (b:=max (3*a) (3*a+i+1-c))
        (d:=3*a+i) P (cut a c P (a+i)) (by omega) (by omega) (by
          intro t u v; exact and_congr_right fun _ => by unfold D; omega)
    rw [add _ (j:=3*a+1) (by omega) (by omega),pop,ite_eq_left (Nat.le_refl _),
        pop0 (l:=3*a) (r:=3*a) (by intro t j k; omega),Nat.zero_add] at e
    exact e

theorem shrink (f : Front a c (Physical.Board a c) (3*a) P) :
    Front a c (Physical.Board a c) (2*a) P :=
  ⟨f.1,fun y i => f.2.1 _ (by omega),f.2.2⟩

theorem full (r : Region a c) (f : Front a c (Physical.Board a c) (3*a) P)
    (l : 2*a≤x) (u : x<3*a) : P x :=
  f.2.1 _ u ⟨by omega,(Physical.monoid r.2.1).mp ((member r x).mpr (.inr (.inr l)))⟩

theorem generator (r : Region a c) (f : Front a c (Physical.Board a c) (3*a) P)
    (h : i+c≤a) :
    goodAt a c off P (a+i) ↔
      window a c P i%2=0 ∧
      ((a%2=c%2 ∧ i%2=0 ∧ (c%2=1 ∨ c≤i+1)) ∨
       (c%2=1 ∧ i%2=1 ∧ i+1<c ∧ ¬P (3*a))) := by
  have := r.1
  have := r.2.1
  unfold window
  obtain ⟨p,s,l⟩ := contact r (shrink f) h
  obtain ⟨m,n,t⟩ := counts (P:=P) r h
  rw [popfull (fun _ u v => full r f u (by omega))] at m
  rw [popfull (fun _ u v => full r f (by omega) v)] at n
  rw [goodAt,and_iff_right p,result s,test]
  have e : Even a c (cut a c P (a+i)) ↔
      pop P (max (3*a) (3*a+i+1-c)) (3*a+i)%2=0 ∧
      a%2=c%2 ∧ i%2=0 ∧ (c%2=1 ∨ c≤i+1) := by unfold Even; omega
  rw [e]
  by_cases o : i%2=1 ∧ c%2=1 ∧ i+1<c
  · have u : Least a c (cut a c P (a+i)) (2*a) :=
      ⟨by omega,by omega,⟨full r f (by omega) (by omega),by unfold D; omega⟩,by intro t b k; omega⟩
    have v : Last a c (cut a c P (a+i)) (3*a-1) :=
      ⟨by omega,by omega,⟨full r f (by omega) (by omega),by unfold D; omega⟩,by intro t b k; omega⟩
    have q : first a (cut a c P (a+i))=bit P (3*a) := by
      unfold first bit cut
      rw [and_iff_left (show ¬D a c (a+i) (3*a) by unfold D; omega)]
    have bitf : bit P (3*a)=0 ↔ ¬P (3*a) := by
      unfold bit; split <;> simp_all
    have dig : bit P (3*a)≤1 := by unfold bit; split <;> omega
    constructor
    · rintro (he|⟨_,_,d,y,w,g,k,j⟩)
      · omega
      have := g.eq u
      have := k.eq v
      exact ⟨by omega,.inr ⟨by omega,by omega,by omega,bitf.mp (by omega)⟩⟩
    · rintro ⟨z,hw⟩
      have := bitf.mpr (show ¬P (3*a) from (hw.resolve_left (by omega)).2.2.2)
      exact .inr ⟨by omega,by omega,by omega,_,_,u,v,by omega⟩
  · have no : ¬Odd a c (cut a c P (a+i)) := by
      rintro ⟨d,j,_⟩; omega
    rw [or_iff_left no,or_iff_left (show ¬(c%2=1 ∧ i%2=1 ∧ i+1<c ∧ ¬P (3*a)) from
      fun t => o ⟨t.2.1,t.1,t.2.2.1⟩)]

end
end Gap
