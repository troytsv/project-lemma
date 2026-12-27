import CWatch
namespace Current

namespace Watch
variable {M : Monitor} {code : Tile → Nat} {p : Sheet} {g : Line} {u v : Tile}
         {b n : Nat} {x y : Bool} {w : List Tile} {D : Order} {P : Pos}

theorem band {z j : Nat} (h : z.testBit j=false) : (2^j) &&& z=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : j=i
  · subst i; simp [h]
  simp [e]

theorem remains {d e : Role} (h : fits b n e y=true)
    (f : d.site=true → e.site=true → y=true → x=false → e.ahead d.later≠true)
    (s : d.site=true → e.site=true → x=true → y=false → d.back e.prior≠true) :
    fits (forbid b d x) (needs n d x) e y=true := by
  by_cases v : e.site=true
  · by_cases z : d.site=true
    · cases x <;> cases y
      · simpa [fits,needs] using h
      · by_cases t : d.later=0
        · simpa [forbid,needs,t] using h
        have a := f z v rfl rfl
        simp [Role.ahead,v,t] at a
        simp [fits,v] at h
        simp [fits,v,forbid,z,t,Nat.and_or_distrib_right,band a,h]
      · by_cases t : e.prior=0
        · simp [fits,t]
        have a := s z v rfl rfl
        simp [Role.back,z,t] at a
        simp [fits,v,t] at h
        simp [fits,v,needs,z,a,h]
      simpa [forbid,needs,fits] using h
    simpa [forbid,needs,z] using h
  simp [fits,v]

def down (D : Order) (w : List Tile) (P : Pos) :=
  ∀ i j, active w i → active w j → P j → D i j → P i

theorem track (v : Valid M code p w) (q : has p g) (o : List.Pairwise (connected D) w)
    (u : down D w P) (h : ∀ t∈w, fits g.ban g.need t.d (feed P t)=true) :
    (run (feed P) w g.z=1 ↔ M.yes (scan M code (feed P) w g.s)=true) := by
  induction v generalizing g with
  | stop e =>
    obtain ⟨i,b,rfl⟩ := q
    have t := fromEach e b
    have k := beq_iff_eq.mp t
    rw [run,scan,←k,beq_iff_eq]
  | @step p l r t w d _ ih =>
    rw [List.pairwise_cons] at o
    have a : ∀ x, active w x → active (t::w) x := by
      rintro x ⟨v,m,s,c⟩
      exact ⟨v,List.mem_cons.mpr (.inr m),s,c⟩
    refine ih (feed P t) (feedGood P t) (d g q (feed P t) (h t (by simp))) o.2
      (fun x y b c=>u x y (a x b) (a y c)) ?_
    intro j m
    apply remains (h j (by simp [m]))
    · intro s b e f l
      simp [feed,s,b] at e f
      exact f (u t.x j.x ⟨t,by simp,s,rfl⟩ ⟨j,by simp [m],b,rfl⟩ e
        ((o.1 j m s b).1.mpr l))
    · intro s b e f l
      simp [feed,s,b] at e f
      exact f (u j.x t.x ⟨j,by simp [m],b,rfl⟩ ⟨t,by simp,s,rfl⟩ e
        ((o.1 j m s b).2.mpr l))

theorem entry {z} (v : Valid M code p w) (q : has p ⟨z,0,0,0⟩)
    (o : List.Pairwise (connected D) w) (u : down D w P) :
    (accepts w z P ↔ M.yes (scan M code (feed P) w 0)=true) :=
  track v q o u (by intro t _; cases k : feed P t <;> simp [fits])

theorem scanAppend {w l : List Tile} {x : Nat} {f : Feed} :
    scan M code f (w++l) x=scan M code f l (scan M code f w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons u w ih => simp only [List.cons_append,scan,ih]
#print axioms entry
end Watch

end Current
