import CrestPassFifthCycle
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000


variable {z : Nat}

theorem full (s : Params a c r m) (l : 4*a≤x) : Physical.Board a c x := by
  rw [show x=2*a+(x-2*a) by omega]
  exact fullAfter (complete s) (by omega) _

theorem entry (s : Params a c r m) (l : 4*a≤x) :
    row a c z j u b x ↔ x<5*a ∧ x≠4*a+2 ∧ x≠4*a+z ∧ x≠4*a+j ∧ x≠4*a+u ∧ x≠4*a+b :=
  and_iff_right (full s l)

theorem complement (P : Board) (l r : Nat) :
    pop P l r + pop (fun i=>¬P i) l r = r-l := by
  induction r with
  | zero => simp [pop]
  | succ r ih =>
    rw [pop,pop]
    by_cases h : P r
    · rw [bit1 h,bit0 (P:=fun i=>¬P i) (by simpa using h)]
      split <;> omega
    rw [bit0 h,bit1 (P:=fun i=>¬P i) h];split <;> omega

theorem deck (s : Params a c r m) (d : z≤1) (l : 3≤j) (v : j<a)
    (e : u=2 ∧ b=2 ∨ 3≤u ∧ u<a ∧ 3≤b ∧ b<a ∧ u≠b ∧ j≠u ∧ j≠b) :
    Desk a c (1-z) (row a c z j u b) := by
  have :=s.away;have :=s.length;have :=s.size;have :=s.even;have :=s.em
  refine ⟨frontRoom (complete s) (by omega) ⟨fun _ p=>p.1,?_,?_⟩,fun _ p=>p.2.1,?_,?_⟩
  · intro x h p; exact ⟨p,by omega⟩
  · intro y t x p g; unfold row at t;unfold D at g; exact ⟨p,by omega⟩
  · intro i h;rw [entry s (by omega)];omega
  let H:=fun i=>¬row a c z j u b i
  have cnt : pop (row a c z j u b) (4*a+3) (5*a) + pop H (4*a+3) (5*a) = 5*a-(4*a+3) :=
    complement _ _ _
  rcases e with ⟨rfl,rfl⟩ | e
  · have k : pop H (4*a+3) (5*a)=1 := by
      apply popSingle (x:=4*a+j) (by omega) (by omega)
      · unfold H;rw [entry s (by omega)];omega
      intro t l g p;unfold H at p;rw [entry s (by omega)] at p;omega
    omega
  have g : pop H (4*a+3) (5*a)=3 := by
    let U : Board:=fun i=>i=4*a+j ∨ i=4*a+u
    have f:=Current.Wide.Arch.CrestPass.Incline.double (P:=U) (l:=4*a+3) (r:=5*a)
      (i:=4*a+j) (x:=4*a+u) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by intro;intro;intro;rfl)
    have k:=popDrop (Q:=U) (P:=H) (by omega : 4*a+3≤4*a+b) (by omega : 4*a+b<5*a)
      (by unfold H;rw [entry s (by omega)];omega)
      (by intro t d g;unfold U H;rw [entry s (by omega)];omega)
    omega
  omega

theorem deckFlag (s : Params a c r m) (l : 10≤m) (vl : 4≤v) (w : v≤m)
     (f : u≤m) (k : 3≤j) (h : j<a) :
    Flag a (r-1) (row a c 0 j u (r-1+v)) := by
  have :=s.away;have :=s.length;have :=s.em
  by_cases e : j=r-1+3
  · right
    let Q:=row a c 0 j u (r-1+v)
    have g : pop (fun i=>¬Q i) (4*a+(r-1)+3) (5*a)=2 := by
      refine Current.Wide.Arch.CrestPass.Incline.double
        (i:=4*a+j) (x:=4*a+(r-1+v)) (by omega) (by omega) (by omega)
        (by omega) (by omega) ?_
      intro i l b;unfold Q;rw [entry s (by omega)];omega
    have :=complement Q (4*a+(r-1)+3) (5*a)
    change pop Q _ _%2=0;omega
  left;rw [entry s (by omega)];omega

#print axioms deck
#print axioms deckFlag

end
end Screen.DuoPass.FifthHigh
