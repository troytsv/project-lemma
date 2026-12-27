import DuoPassYDebt
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


namespace Cycle

open Screen.Coast
variable {W T : Board}

theorem plain (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (q2 : ¬P (3*a+2)) (t : ∀ z, P z → z≤4*a)
    (b j : Nat) (l : (j=0 ∧ b=0) ∨ (b=1 ∧ 3≤j ∧ j≤a))
    (v : Pairs a k m W) (h : W (3*a+j) ∨ j=0)
    (cut1 : ∀ z, 3≤z → z≤a → (T (3*a+z) ↔ W (3*a+z) ∧ z≠j))
    (r : Covers a k m T)
    (cut2 : ∀ z, 3≤z → z≤a → (P (3*a+z) ↔ T (3*a+z) ∧ (z≠m+1 ∨ b=0))) :
    Loss a c off P := by
  have := s.w; have := s.l; have := s.e; have := s.sum; have := s.offset
  have no : j≤m ∨ k+4≤j := by
    obtain ⟨x,u,w,p⟩:=r
    apply Classical.byContradiction; intro g
    exact ((cut1 _ (by omega) (by omega)).mp (p j (by omega) (by omega))).2 rfl
  have info (z) (l : 3≤z) (u : z≤a) (p : z≠m+1) :
      P (3*a+z) ↔ W (3*a+z) ∧ z≠j := by rw [cut2 _ l u, cut1 _ l u]; simp [p]
  have e (z) (l : 1≤z) (u : z≤3) : P (3*a+k+z) := by
    rw [Nat.add_assoc,info _ (by omega) (by omega) (by omega)]
    exact ⟨v.mid _ (by omega) (by omega),by omega⟩
  have count : pop (CrestPass.hole a P) (m+1) (k+1)=b := by
    rcases l with ⟨_,rfl⟩|⟨rfl,_⟩
    · apply pop0
      intro z l u p; exact p ((cut2 _ (by omega) (by omega)).mpr
        ⟨(cut1 _ (by omega) (by omega)).mpr ⟨v.mid _ (by omega) (by omega),by omega⟩,.inr rfl⟩)
    have d : CrestPass.hole a P (m+1) := by unfold CrestPass.hole;rw [cut2 _ (by omega) (by omega)];omega
    apply popSingle (by omega) (by omega) d
    intro z l u p; unfold CrestPass.hole at p
    rw [cut2 _ (by omega) (by omega),cut1 _ (by omega) (by omega),
      and_iff_right (v.mid _ (by omega) (by omega))] at p
    omega
  have low (x) (l : 3≤x) (u : x<m) (o : x%2=1) :
      cost (ink P (3*a+(x+1))) (ink P (3*a+x)) = mark j x := by
    rw [←Nat.add_assoc]
    exact toll h l (v.lo x l u o) (info _ l (by omega) (by omega))
      (by rw [Nat.add_assoc];exact info _ (by omega) (by omega) (by omega))
  have high (x) (l : 2≤x) (u : x≤m) (o : x%2=0) :
      cost (ink P (3*a+k+(x+1))) (ink P (3*a+k+x)) = mark j (k+x) := by
    have h' : W (3*a+(k+x)) ↔ W (3*a+(k+x)+1) := by
      by_cases z : x=2
      · rw [Nat.add_assoc];exact iff_of_true (v.mid _ (by omega) (by omega))
          (v.mid _ (by omega) (by omega))
      rw [←Nat.add_assoc]; exact v.hi x (by omega) u o
    rw [Nat.add_assoc (3*a),Nat.add_assoc (3*a),←Nat.add_assoc k x,←Nat.add_assoc]
    exact toll h (by omega) h' (info _ (by omega) (by omega) (by omega))
      (by rw [Nat.add_assoc,Nat.add_assoc];exact info _ (by omega) (by omega) (by omega))
  refine decode s f q0 q1 q2 t e b (by omega) count (debt k m j) ?_ ?_ ?_
  · have g := inBand (i:=m-1) (by omega) (by omega) r cut2 (by omega) (by omega)
    have y := low (m-1) (by omega) (by omega) (by omega)
    have z := high (m-2) (by omega) (by omega) (by omega)
    have w := high m (by omega) (by omega) (by omega)
    rw [show 3*a+k+(m+1)=4*a by omega] at w
    rw [show m-2+1=m-1 by omega] at z
    rw [show m-1-1=m-2 by omega,show m-1+1=m by omega] at g
    rw [show m-1+1=m by omega] at y
    refine .inl ⟨g,.inl ⟨by omega,?_⟩⟩
    rw [y,z,w]; exact boundary s.l s.w (by omega)
  · intro i l u o
    have z := high (i-1) (by omega) (by omega) (by omega)
    rw [show i-1+1=i by omega] at z
    refine .inl ⟨inBand l (by omega) r cut2 (by omega) (by omega),.inl ⟨?_,?_⟩⟩
    · unfold debt;split <;> omega
    rw [z,low _ l (by omega) o];exact pay l (by omega) (by omega) j no
  unfold debt; split <;> omega

theorem noY (s : Bounds a c k m) : NoY a c k m := by
  constructor
  · intro P f q0 q1 q2 t v r
    exact plain s f q0 q1 q2 t 0 0 (.inl ⟨rfl,rfl⟩) v (.inr rfl)
      (fun _ l _ => (and_iff_left (by omega)).symm) r
      (fun _ _ _ => (and_iff_left (.inr rfl)).symm)
  intro P W f q0 q1 q2 t d r h
  obtain ⟨T,v,j,l,u,w,c⟩:=d
  exact plain s f q0 q1 q2 t 1 j (.inr ⟨rfl,l,u⟩) v (.inl w) c r
    (fun z l u => by rw [h _ l u];simp)
#print axioms noY
end Cycle

end
end Screen.DuoPass.Y

