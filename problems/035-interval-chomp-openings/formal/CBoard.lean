import CThreat
namespace Current

abbrev Pos := Nat → Prop
abbrev Order := Nat → Nat → Prop
open Classical in
noncomputable def feed (P : Pos) : Feed := fun u=>
  if u.d.site then decide (P u.x) else decide (u.x=1)
def take (D : Order) (P : Pos) (x : Nat) : Pos := fun y=>P y ∧ ¬D x y
def active (w : List Tile) (x : Nat) := ∃ u∈w, u.d.site=true ∧ x=u.x
def connected (D : Order) (u v : Tile) :=
  u.d.site=true → v.d.site=true →
    (D u.x v.x ↔ v.d.ahead u.d.later=true) ∧ (D v.x u.x ↔ u.d.back v.d.prior=true)
def accepts (w : List Tile) (s : Nat) (P : Pos) := run (feed P) w s=1

variable {p : Page} {w a b : List Tile} {u : Tile} {P : Pos} {D : Order}
         {f g : Feed} {i x y z : Nat}

theorem runEq (v : ∀ j∈w, f j=g j) : run f w z=run g w z := by
  induction w generalizing z with
  | nil => rfl
  | cons j l ih =>
    rw [run,run,v j (by simp)]; exact ih (fun k e=>v k (by simp [e]))

theorem runAppend : run f (a++b) z=run f b (run f a z) := by
  induction a generalizing z with
  | nil => rfl
  | cons j l ih => rw [List.cons_append,run,run,ih]

theorem feedGood (P : Pos) : fits (feed P) := by
  intro u h; simp [feed,h]

theorem Wired.bound (g : Wired p w) (v : u∈w) : u.d.prior<3 := by
  induction g with
  | stop => simp at v
  | @more p l r t z d k ih =>
    rcases List.mem_cons.mp v with rfl|h
    · exact d.bound
    exact ih _ (feedGood (fun _=>True) t) h

theorem struck (o : List.Pairwise (connected D) (a++u::b)) (self : D u.x u.x)
    (site : u.d.site=true) :
    strike (feed P) ⟨y,z,z,z⟩ a u b=run (feed (take D P u.x)) (a++u::b) z := by
  rw [List.pairwise_append,List.pairwise_cons] at o
  have l : ∀ v∈a, behind (feed P) u.d.prior v=feed (take D P u.x) v := by
    intro v j
    by_cases e : v.d.site=true
    · have q := (o.2.2 v j u (by simp) e site).2
      apply Bool.eq_iff_iff.mpr; simp [behind,feed,e]; simp [take,q]
    simp [behind,feed,Role.back,e]
  have r : ∀ v∈b, ahead (feed P) u.d.later v=feed (take D P u.x) v := by
    intro v j
    by_cases e : v.d.site=true
    · have q := (o.2.1.1 v j site e).1
      apply Bool.eq_iff_iff.mpr; simp [ahead,feed,e]; simp [take,q]
    simp [ahead,feed,Role.ahead,e]
  have no : feed (take D P u.x) u=false := by simp [feed,take,self,site]
  have eq : (Keys.mk y z z z).atTag u.d.prior=z := by simp [Keys.atTag]
  rw [strike,eq,runAppend,run,no,runEq l,runEq r]

theorem test (cert : Wired p w) (head : reaches p ⟨y,z,z,z⟩)
    (refl : ∀ j, D j j) (order : List.Pairwise (connected D) w) (P : Pos) :
    accepts w z P ↔ ¬(accepts w y P ∨ ∃ x, active w x ∧ P x ∧ accepts w z (take D P x)) := by
  have t : threat (feed P) w ⟨y,z,z,z⟩ ↔
      ∃ x, active w x ∧ P x ∧ accepts w z (take D P x) := by
    constructor
    · rintro ⟨a,u,b,rfl,_,s,v,h⟩
      rw [struck order (refl _) s] at h
      exact ⟨u.x,⟨u,by simp,s,rfl⟩,by simpa [feed,s] using v,h⟩
    rintro ⟨_,⟨u,v,s,rfl⟩,h,k⟩
    have r := cert.bound v
    obtain ⟨a,b,rfl⟩ := List.append_of_mem v
    exact ⟨a,u,b,rfl,r,s,by simp [feed,h,s],(struck order (refl _) s).trans k⟩
  exact (cert.correct (feedGood P) head).trans (by rw [t]; rfl)
#print axioms test

end Current
