import DuoPassJPool
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

namespace Word

def phase (f : Nat → Joint) (late : Bool) (j z d : Nat) :=
  (d=2 ∧ z<j) ∨ (d=1 ∧ z=j) ∨ (d=0 ∧ z>j ∧ late=false) ∨
    (d=4 ∧ j≤z ∧ late=true) ∨
    (d=3 ∧ late=true ∧ ∃ y, j<y ∧ y<z ∧ (f y).q=false)

theorem run (f : Nat → Joint) (j : Nat) (late : Bool) (l : 3≤j) (o : j%2=1)
    (b : f 1=behindH) (a : f 2=solid) (r : Nat) (s : Stamp)
    (w : ∀ y, 3≤y → y≤3+2*r →
      f y=form (f y).q (decide (y≠j+1 ∨ late=true)))
    (d : ∀ y, 3≤y → y≤3+2*r → y%2=1 →
      if y=j then (f y).q=false ∧ (f (y+1)).q=true else (f y).q=(f (y+1)).q)
    (h : s ∈ pool) (p : s.prev=(f (3+2*r+1)).q) (v : phase f late j (3+2*r) s.debt) :
    CrestRead.inside f ⟨true,true,s.tip⟩ r s.active=1 := by
  induction r generalizing s with
  | zero =>
    rw [CrestRead.inside,a,b]
    have z := atStop h
    have u := d 3 (by omega) (by omega) rfl
    have w' : f 3=form (f 3).q true := by
      simpa [show 3≠j+1 by omega] using w 3 (by omega) (by omega)
    rw [w']
    by_cases q : j=3
    · rw [ite_eq_left q.symm] at u
      have v' : s.debt=1 ∨ s.debt=4 ∧ s.prev=true := by
        rcases v with h|h|h|h|⟨_,_,y,_⟩
        · omega
        · exact .inl h.1
        · omega
        · exact .inr ⟨h.1,p.trans u.2⟩
        omega
      rw [u.1]
      unfold stop at z;rw [ite_eq_left v'] at z;exact z
    have dh : s.debt=2 := by
      rcases v with h|h|h|h|⟨_,_,y,_⟩ <;> omega
    rw [ite_eq_right (Ne.symm q)] at u
    rw [u,←p]
    simpa only [stop,dh,show (2:Nat)≠4 by decide,show (2:Nat)≠1 by decide,
      false_and,or_self,ite_false,ite_true] using z
  | succ r ih =>
    rw [CrestRead.inside]
    let z := 3+2*(r+1)
    have ze : z=3+2*r+1+1 := by unfold z;omega
    have d' := d z (by omega) (by omega) (by omega)
    have w' : f z=form (f z).q true := by
      simpa [show z≠j+1 by omega] using w z (by omega) (by omega)
    let y := 3+2*r+1
    have ye : y+1=z := ze.symm
    have w'' := w y (by unfold y;omega) (by omega)
    have claim (u : Stamp) (t : u∈pool) (e : u.prev=(f y).q)
        (i : phase f late j (3+2*r) u.debt) (b : u.tip=s.tip)
        (g : stride (f z) (f y) s.active=u.active) :
        CrestRead.inside f ⟨true,true,s.tip⟩ r (stride (f z) (f y) s.active)=1 := by
      rw [g,←b];exact ih u (fun x l u=>w x l (by omega)) (fun x l u t=>d x l (by omega) t) t e i
    by_cases q : z=j
    · rw [ite_eq_left q] at d'
      have v' : s.debt=1 ∨ s.debt=4 ∧ s.prev=true := by
        change phase f late j z s.debt at v
        rcases v with h|h|h|h|⟨_,_,u,_⟩
        · omega
        · exact .inl h.1
        · omega
        · exact .inr ⟨h.1,p.trans d'.2⟩
        omega
      refine claim (unite s (f y).q) (meet h v' _) rfl (.inl ⟨rfl,by omega⟩) rfl ?_
      rw [w',d'.1,w'',decide_eq_true (show y≠j+1 ∨ late=true by left;omega)]
      rfl
    rw [ite_eq_right q,←p] at d'
    have ne : s.debt≠1 := by unfold phase at v;unfold z at q;omega
    rw [d'] at w'
    by_cases edge : ¬(y≠j+1 ∨ late=true)
    · have eq : y=j+1 := by omega
      have hd : s.debt=0 := by
        change phase f late j z s.debt at v
        rcases v with h|h|h|h|⟨_,u,_⟩
        · omega
        · omega
        · exact h.1
        · exact False.elim (edge (.inr h.2.2))
        · exact False.elim (edge (.inr u))
      rw [decide_eq_false edge] at w''
      rw [eq] at w''
      have t := d j l (by omega) o
      rw [ite_eq_left rfl] at t
      rw [t.2,←eq] at w''
      refine claim (splitA s) (fracture h hd) (by rw [eq,t.2];rfl)
        (.inr (.inl ⟨rfl,by omega⟩)) rfl ?_
      rw [w',w''];rfl
    rw [decide_eq_true (Classical.byContradiction edge)] at w''
    refine claim (onward s (f y).q) (more h ne _) rfl ?_ rfl ?_
    · change phase f late j (3+2*r) (if s.debt=3 ∧ (!(f y).q)=true then 4 else s.debt)
      change phase f late j z s.debt at v
      rcases v with h|h|h|h|⟨dh,pb,i,g,t,l'⟩
      · exact .inl ⟨by split <;> omega,by omega⟩
      · omega
      · exact .inr (.inr (.inl ⟨by split <;> omega,by have g := (Classical.byContradiction edge).resolve_right (by rw [h.2.2];decide);omega,h.2.2⟩))
      · exact .inr (.inr (.inr (.inl ⟨by split <;> omega,by omega,h.2.2⟩)))
      by_cases e : (f y).q=false
      · exact .inr (.inr (.inr (.inl ⟨by rw [ite_eq_left ⟨dh,by rw [e];rfl⟩],by omega,pb⟩)))
      exact .inr (.inr (.inr (.inr ⟨by simp [dh,e],pb,i,g,by
        have : i≠3+2*r := by
          intro q;rw [q] at l'
          have eq :=d (3+2*r) (by omega) (by omega) (by omega)
          rw [ite_eq_right (show 3+2*r≠j by omega)] at eq
          exact e (eq.symm.trans l')
        have : i≠y := by intro q;rw [q] at l';contradiction
        omega,l'⟩)))
    rw [w',w''];rfl
#print axioms run
end Word

end
end Screen.DuoPass.Y.Jump

