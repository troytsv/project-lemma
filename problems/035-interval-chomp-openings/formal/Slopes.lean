import Terrain
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}

variable {x y : Node}
variable (s : Shape a c i k h q d)
include s

theorem Shape.regular (u : Inside i h q d x) (v : Inside i h q d y)
    (p : x.t+n=y.t) :
    (offset k i x≤offset k i y ∧ offset k i y≤offset k i x+n*k) ↔
    x=y ∨ (x.up=y.up ∧ x.t<y.t ∧ y.j≤x.j) := by
  have eq := congrArg (fun t => t*k) p
  change (x.t+n)*k=y.t*k at eq
  rw [Nat.add_mul] at eq
  have l : n=0 ∧ n*k=0 ∨ 0<n ∧ k≤n*k := by
    by_cases b : n=0
    · simp [b]
    have := Nat.mul_le_mul_right k (show 1≤n by omega)
    rw [Nat.one_mul] at this; omega
  have := s.small; have := s.sides; have := s.rem
  cases x with | mk b t j =>
    cases y with | mk e r g =>
      cases b <;> cases e <;>
       simp only [Inside,offset,Node.mk.injEq,Bool.false_eq_true,
        Bool.true_eq_false,true_and,false_and,or_false,false_or,↓reduceIte] at * <;> try omega
      all_goals exact iff_of_false (by rintro ⟨q1,q2⟩; omega) (fun f => f)

theorem Shape.traverse (e : num a k i x+n*a≤num a k i y)
    (w : num a k i y≤num a k i x+n*a+n*k) :
    Hit a c (num a k i x) (num a k i y) := by
  have hk : k=a-c := by have := s.width; omega
  refine ⟨n*a+(num a k i y-(num a k i x+n*a)),rowS s.lt _ _ ?_,by omega⟩
  rw [← hk]; omega

theorem Shape.hits (u : Inside i h q d x) (v : Inside i h q d y) :
    Hit a c (num a k i x) (num a k i y) ↔ Below q d x y := by
  constructor
  · rintro ⟨b,hb,he⟩
    obtain ⟨n,j,rfl,hj⟩ := repr hb
    rw [show a-c=k by have := s.width; omega] at hj
    rcases s.locate u v (n:=n) (by omega) (by omega) with ⟨z,t⟩|⟨_,e⟩
    · exact ((s.regular u v z).mp t).imp_right Or.inl
    exact .inr (.inr e)
  intro e
  have build (n) (l : x.t+n=y.t) (e : x=y ∨ x.up=y.up ∧ x.t<y.t ∧ y.j≤x.j) :
      Hit a c (num a k i x) (num a k i y) := by
    have z := (s.regular u v l).mpr e
    have q := congrArg (fun t => (1+t)*a) l
    change (1+(x.t+n))*a=(1+y.t)*a at q
    rw [← Nat.add_assoc,Nat.add_mul (1+x.t)] at q
    apply s.traverse (n:=n) <;> unfold num <;> omega
  rcases e with e|e|⟨f,g,w,l⟩
  · exact build 0 (by rw [e,Nat.add_zero]) (.inl e)
  · exact build (y.t-x.t) (by omega) (.inr e)
  let n := y.t+1-x.t
  have : x.t+n=y.t+1 := by have := u.1; unfold n; omega
  have u1 := u.1
  have b := Nat.mul_le_mul_right k (show 1≤n by omega)
  rw [Nat.one_mul] at b
  have z := congrArg (fun t => (1+t)*a) this
  change (1+(x.t+n))*a=(1+(y.t+1))*a at z
  rw [← Nat.add_assoc,← Nat.add_assoc,Nat.succ_mul,Nat.add_mul (1+x.t)] at z
  have ux : x.j≤i := by unfold Inside at u; simp [f] at u; omega
  have vy : y.j<d := by unfold Inside at v; simp [g,w] at v;omega
  have := s.div; have := s.small
  have id : offset k i y=y.t*k+i+y.j := by simp [offset,g]
  rw [w] at id
  have hb : offset k i x=i-x.j := by simp [offset,f]
  apply s.traverse (n:=n) <;> unfold num <;> omega

theorem Shape.inject (u : Inside i h q d x) (v : Inside i h q d y)
    (e : num a k i x=num a k i y) : x=y := by
  have a := (s.hits u v).mp (by rw [e]; exact Fixed.self ..)
  have b := (s.hits v u).mp (by rw [e]; exact Fixed.self ..)
  rcases a with w|w|w <;> rcases b with z|z|z <;>
   first | assumption | exact z.symm | omega | grind


end
end Twins
