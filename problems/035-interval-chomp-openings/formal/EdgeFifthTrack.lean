import EdgeFifthLineTail
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def mass (a k : Nat) (P : Board) (i : Nat) :=
  pop P (3*a+3) (3*a+i+1) + pop P (3*a+k+3) (3*a+k+i+1)
def weight (g : Joint) := g.q.toNat+g.h.toNat

theorem more (a k : Nat) (P : Board) (l : 2≤i) :
    mass a k P (i+1)=mass a k P i+weight (joint a k P (i+1)) := by
  have val (j) : (ink P j).toNat=bit P j := by
    rcases digit P j with h|h
    · rw [onB.mpr h.2,h.1];rfl
    rw [offB.mpr h.2,h.1];rfl
  unfold mass
  rw [grow _ (by omega),grow _ (l:=3*a+k+3) (by omega)]
  simp only [joint,weight,val,←Nat.add_assoc];omega

structure Track where
  countIt : Bool
  linked : Bool
  start : List (Joint × Joint × Nat)
  thru : List (Nat × Nat)
  finish : List (Joint × Joint)
  top : Bool
  target : Nat

def Track.tag (t : Track) (g : Joint) (n : Nat) :=
  (if t.countIt then 2*(n%2) else 0) + if t.linked then g.q.toNat else 0

def Track.begin (t : Track) (d : Nat) :=
  t.start.all fun p=> glyphs.all fun v=>
    decide ((openAt p.1 p.2.1 v p.2.2,t.tag v (d+weight v)) ∈ t.thru)
def Track.step (t : Track) :=
  t.thru.all fun p=> glyphs.all fun v=> glyphs.all fun w=> [0,1].all fun n=>
    if t.tag v (n+weight w+weight v) = p.2 then
      decide ((stride v w p.1,t.tag w n) ∈ t.thru)
    else true
def Track.done (t : Track) :=
  t.thru.all fun p=> glyphs.all fun v=>
    if t.tag v (weight v) = p.2 then
      t.finish.all fun w=>decide (doneAt v w.1 w.2 ⟨true,true,t.top⟩ p.1=t.target)
    else true

def Track.accept (t : Track) (d : Nat) := t.begin d && t.step && t.done

theorem Track.visit {t : Track} {d s : Nat} (h : t.accept d=true)
    (g : Nat → Joint) (n : Nat) (len : 3+2*n+3=m)
    (beginAt : (g m,g (m-1),s) ∈ t.start)
    (last : (g 2,g 1) ∈ t.finish)
    (eq : t.countIt=true → mass a k P (m-2)%2=d%2)
    (mid : ∀ j, 3≤j → j≤m-2 → g j ∈ glyphs ∧ g j=joint a k P j)
    (linked : t.linked=true → ∀ j, 3≤j → j<m-2 → j%2=1 → (g j).q=(g (j+1)).q) :
    CrestRead.inside g ⟨true,true,t.top⟩ n (header n g s)=t.target := by
  simp only [Track.accept,Bool.and_eq_true] at h
  have modTag (u v : Joint) (i j : Nat) (e : t.countIt=true → i%2=j%2)
      (q : t.linked=true → u.q=v.q) : t.tag u i=t.tag v j := by
    unfold tag
    split <;> split <;> first | rfl | (simp [e ‹_›,q ‹_›]) | rw [e ‹_›] | rw [q ‹_›]
  have up (i : Nat) (l : 2≤i) (r : i+1≤m-2) :
      mass a k P (i+1)=mass a k P i+weight (g (i+1)) := by
    rw [more _ _ _ l,(mid _ (by omega) r).2]
  have base : mass a k P 3=weight (g 3) := by
    have f:=up 2 (by omega) (by omega)
    have z : mass a k P 2=0 := by unfold mass; rw [pop0 (by intros;omega),pop0 (by intros;omega)]
    rw [z,Nat.zero_add] at f;exact f
  have st : (header n g s,t.tag (g (3+2*n)) (mass a k P (3+2*n))) ∈ t.thru := by
    have x:=List.all_eq_true.mp (List.all_eq_true.mp h.1.1 _ beginAt) _
      (mid (m-2) (by omega) (by omega)).1
    rw [decide_eq_true_eq] at x
    rw [header,len,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega,
      modTag _ (g (m-2)) _ (d+weight (g (m-2))) ?_ ?_]
    · exact x
    · intro c
      have v:=eq c
      rw [show m-2=3+2*n+1 by omega] at v ⊢
      rw [up _ (by omega) (by omega)] at v
      omega
    intro c
    rw [show m-2=3+2*n+1 by omega]
    exact linked c _ (by omega) (by omega) (by omega)
  suffices go : ∀ b x, 3+2*b≤m-3 → (x,t.tag (g (3+2*b)) (mass a k P (3+2*b))) ∈ t.thru →
      CrestRead.inside g ⟨true,true,t.top⟩ b x=t.target from go n _ (by omega) st
  intro b
  induction b with
  | zero =>
    intro x l r
    change (x,t.tag (g 3) (mass a k P 3)) ∈ t.thru at r
    rw [base] at r
    have w:=List.all_eq_true.mp (List.all_eq_true.mp h.2 _ r) _ (mid 3 (by omega) (by omega)).1
    rw [ite_eq_left rfl] at w
    have z:=List.all_eq_true.mp w _ last
    rw [decide_eq_true_eq] at z
    exact z
  | succ b ih =>
    intro x l r
    let j:=3+2*b
    change (x,t.tag (g (j+1+1)) (mass a k P (j+1+1))) ∈ t.thru at r
    have q:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      h.1.2 _ r) _ (mid (j+1+1) (by unfold j;omega) (by unfold j;omega)).1) _
      (mid (j+1) (by unfold j;omega) (by unfold j;omega)).1)
      (mass a k P j%2) (by simp; omega)
    have je : 3≤j ∧ j+2≤m-3 ∧ j%2=1 := by unfold j;omega
    have e : t.tag (g (j+1+1)) (mass a k P j%2+weight (g (j+1))+weight (g (j+1+1))) =
        t.tag (g (j+1+1)) (mass a k P (j+1+1)) := by
      apply modTag _ _ _ _ _ (fun _=>rfl)
      intro _
      rw [up _ (by omega) (by omega),up _ (by omega) (by omega)];omega
    rw [ite_eq_left e,decide_eq_true_eq] at q
    rw [CrestRead.inside]
    apply ih _ (by omega)
    rw [modTag _ (g (j+1)) _ (mass a k P j%2) (by intro _;unfold j;omega)
      (fun e=>linked e j (by omega) (by omega) je.2.2)]
    exact q
#print axioms Track.visit
end
end Screen.DuoPass.EdgeFifth.Solo
