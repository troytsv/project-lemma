import Stagger

namespace Fixed
open JournalSix Interval

variable {a c i x y t : Nat}

theorem meven (h : (a-c)%2=0) (t : Nat) : t*(a-c)%2=0 := by
  rw [Nat.mul_mod,h,Nat.mul_zero]

theorem sameRow (lt : c<a) (hc : 0<c) (b : i≤a-c)
    (oa : a%2=1) (ek : (a-c)%2=0) (ei : i%2=0)
    (e : left a c (a+i) x) :
    left a c (a+i) (buddy a i x) ∧ buddy a i (buddy a i x)=x ∧
    (buddy a i x=x+1 ∨ x=buddy a i x+1) := by
  obtain ⟨t,u,rfl,h⟩ := express lt (by omega) e
  obtain ⟨g,n,v⟩ := mates b (by omega) oa ek ei (meven ek t) h
  rw [atRow _ _ _ _ h.1,atRow _ _ _ _ g.1,n]
  exact ⟨(cell lt (by omega) g.1).mpr g, rfl,by omega⟩

theorem later (lt : c<a) (hc : 0<c) (b : i≤a-c)
    (oa : a%2=1) (ek : (a-c)%2=0) (ei : i%2=0)
    (e : left a c (a+i) x) (g : left a c (a+i) y)
    (hit : Hit a c x y) : Erased a c x (buddy a i x) (buddy a i y) := by
  obtain ⟨t,u,rfl,h⟩ := express lt (by omega) e
  obtain ⟨r,v,rfl,j⟩ := express lt (by omega) g
  have b1 := h.1
  have b2 := j.1
  have q := firstHit hit
  rcases q with s|q
  · right; rw [s]; exact self _ _ _
  have z : t<r := by
    apply Classical.byContradiction
    intro m
    have p := Nat.mul_le_mul_right a (show 1+r≤1+t by omega)
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show t≤r by omega)
  have nk := Nat.mul_le_mul_right (a-c) (show 1≤s by omega)
  rw [Nat.one_mul] at nk
  rw [← Nat.add_assoc] at hit ⊢
  rw [Nat.add_mul] at j
  have m1 := (mates b (by omega) oa ek ei (meven ek t) h).1
  have m2 := (mates b (by omega) oa ek ei (by rw [← Nat.add_mul]; exact meven ek _) j).1
  rw [band lt b1 b2] at hit
  rw [atRow _ _ _ _ b1,atRow _ _ _ _ b2]
  unfold Erased
  rw [band lt b1 m2.1,band lt m1.1 m2.1]
  exact aligned oa ek ei (meven ek t) (meven ek s) nk h j hit

theorem staggered (lt : c<a) (hc : 0<c) (b : i≤a-c)
    (oa : a%2=1) (ek : (a-c)%2=0) (ei : i%2=0) :
    Fixed a c (left a c (a+i)) (buddy a i) := by
  have step := fun x => sameRow (x:=x) lt hc b oa ek ei
  refine ⟨⟨fun _ e => (step _ e).1,fun _ e => (step _ e).2.1,?_⟩,?_,?_⟩
  · intro x e
    have v := (step _ e).2.2
    omega
  · intro x e g
    have v := (step _ e).2.2
    have t := firstHit g
    omega
  · rintro x y h j (hit|hit)
    · exact later lt hc b oa ek ei h j hit
    have g := later lt hc b oa ek ei (step _ h).1 j hit
    rw [(step _ h).2.1] at g
    exact Or.symm g

theorem choose (hc : 0<c) (lt : c<a) :
    init a c x ∧ (∃ f, React a c f (left a c x)) ↔
      a%2=1 ∧ c%2=1 ∧ a≤x ∧ x+c≤2*a ∧ x%2=1 := by
  constructor
  · rintro ⟨e,f,p⟩
    exact necessary hc lt e p.fixed
  · rintro ⟨h,m,v,w,z⟩
    refine ⟨⟨by omega,gen v w⟩,buddy a (x-a),(blind lt).mpr ?_⟩
    have e := staggered (i:=x-a) lt hc (by omega) h (by omega) (by omega)
    rwa [Nat.add_sub_cancel' v] at e

end Fixed
