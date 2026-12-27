import CPins
namespace Current
namespace Pins
noncomputable section
open Watch Bell

def Paper (key : Key) (p : Page) (f : Sheet) (z : Nat) (m : List Ink) :=
  ∃ w, Wired p w ∧ Valid alarm (code key) f w ∧ Printed w m ∧
   ∀ P, (∀ i∈m, matchAt P i) → accepts w z P

def Path (key : Key) (p : Page) (f : Sheet) (z : Nat) (u : List Ink)
    (q : Page) (g : Sheet) (y : Nat) :=
  ∀ v, Paper key q g y v → Paper key p f z (u++v)

variable {key : Key} {p q r : Page} {f g h : Sheet} {t z y j x op : Nat}
         {d : Role} {b : Bool} {u v : List Ink}

theorem done (a : final p=true) (k : ending alarm f=true) : Paper key p f 1 [] :=
  ⟨[],.stop a,.stop k,.nil,by intros; rfl⟩

theorem still : Path key p f z [] p f z := fun _ u=>u

theorem Path.along (a : Path key p f z u q g y) (k : Path key q g y v r h j) :
    Path key p f z (u++v) r h j := by
  intro l t
  rw [List.append_assoc]
  exact a _ (k _ t)

theorem pitch (e : Edge t d p q q) (k : Next alarm op t d f g g) (a : d.site=true)
    (o : key d=op) (v : hop t b z=y) (s : Path key q g y u r h j) :
    Path key p f z (⟨d,x,b⟩::u) r h j := by
  intro l w
  obtain ⟨ws,wire,truth,typed,yes⟩ := s l w
  rw [←o] at k
  refine ⟨⟨t,d,x⟩::ws,.more e (by intro b _; cases b <;> exact wire),
       .step k (by intro b _; cases b <;> exact truth),.bit (i:=⟨d,x,b⟩) a typed,?_⟩
  intro P m
  have eq : feed P ⟨t,d,x⟩=b := by
    have t0 := m ⟨d,x,b⟩ (by simp)
    simp only [feed,a,↓reduceIte]
    exact t0
  rw [accepts,run,eq,v]
  exact yes P fun i e=>m i (List.mem_cons.mpr (.inr e))

theorem leave (e : Edge t branch p q r) (k : Next alarm 0 t branch f g h)
    (o : key branch=0) (v : hop t false z=y) :
    Path key p f z [] q g y := by
  rintro l ⟨ws,wire,truth,typed,yes⟩
  rw [←o] at k
  refine ⟨⟨t,branch,0⟩::ws,.more e ?_,.step k ?_,.skip typed,?_⟩
  · intro b n; have c : b=false := n rfl; subst b;exact wire
  · intro b n; have c : b=false := n rfl; subst b;exact truth
  intro P m
  rw [accepts,run,show feed P ⟨t,branch,0⟩=false by rfl,v]
  exact yes P m

theorem more (e : Edge t branch p q r) (k : Next alarm 0 t branch f g h)
    (o : key branch=0) (v : hop t true z=y) :
    Path key p f z [] r h y := by
  rintro l ⟨ws,wire,truth,typed,yes⟩
  rw [←o] at k
  refine ⟨⟨t,branch,1⟩::ws,.more e ?_,.step k ?_,.skip typed,?_⟩
  · intro b n; have c : b=true := n rfl; subst b;exact wire
  · intro b n; have c : b=true := n rfl; subst b;exact truth
  intro P m
  rw [accepts,run,show feed P ⟨t,branch,1⟩=true by rfl,v]
  exact yes P m
#print axioms pitch
end
end Pins
end Current
