import CrossSuffix
namespace Screen.Coast.Narrow.Shore
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

def Quiet (a c : Nat) (P : Board) := ∀ x,x≤4*a → ¬goodAt a c off P x

theorem topPoint {l r : Nat} (ne : pop P l r≠0) :
    ∃ x,l≤x ∧ x<r ∧ P x ∧ ∀ z,x<z → z<r → ¬P z := by
  induction r with
  | zero => exact False.elim (ne rfl)
  | succ r ih =>
    by_cases g : l≤r
    · by_cases p : P r
      · exact ⟨r,g,by omega,p,fun z l h=>by omega⟩
      rw [grow _ g,bit0 p,Nat.add_zero] at ne
      obtain ⟨x,d,u,b,c⟩:=ih ne
      refine ⟨x,d,by omega,b,?_⟩
      intro z u l
      by_cases w : z=r
      · exact w ▸ p
      exact c z u (by omega)
    obtain ⟨z,u,v,_⟩:=popPoint ne
    omega

theorem Lower.shed (s : Bounds a c k n) (h : Lower a c P) (l : 4*a<x) :
    Lower a c (cut a c P x) := by
  refine ⟨⟨h.f.toReady.keep s.toSize (by omega),
    fun z u v=>⟨h.f.haveAt _ u v,by unfold D;omega⟩⟩,?_,fun z p=>h.cap z p.1⟩
  exact fun z d v=>⟨h.q _ d v,by unfold D;omega⟩

theorem thin (p : P x) (l : 4*a+2≤x) (u : x≤5*a) (c:Nat) :
    pop (cut a c P x) (4*a+2) (5*a+1)+1=pop P (4*a+2) (5*a+1) := by
  apply popDrop l (by omega) p
  intro z b d
  exact and_congr_right fun _=>by unfold D;omega

theorem edgePick (s : Bounds a c k n) (P : Board) (o : pop P (4*a+2) (5*a+1)%2=1) :
    ∃ x,4*a+2≤x ∧ x≤5*a ∧ P x ∧
      pop (cut a c P x) (4*a+2) (4*a+(n+1))%2=0 ∧
      ∀ j,2≤j → j≤n → D a c (3*a+j) x ∨
        pop (cut a c P x) (4*a+2) (4*a+j)%2=0 ∨
        pop (cut a c P x) (4*a+k+j+1) (5*a+1)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rw [Rim.popAdd _ (j:=4*a+(n+1)) (by omega) (by omega)] at o
  by_cases left : pop P (4*a+2) (4*a+(n+1))%2=0
  · obtain ⟨x,l,u,p,low⟩:=popMin (show pop P (4*a+(n+1)) (5*a+1)≠0 by omega)
    have d :=popDrop (Q:=cut a c P x) l u p (by
      intro z b g;exact and_congr_right fun _=>by unfold D;omega)
    refine ⟨x,by omega,by omega,p,?_,?_⟩
    · rw [popEq (Q:=P) (by intro z b g;exact and_iff_left (by unfold D;omega))]
      exact left
    intro j l' u'
    by_cases v : D a c (3*a+j) x
    · exact .inl v
    right;right
    unfold D at v
    rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
      pop0 (l:=4*a+(n+1)) (by intro z b g t;exact low _ b (by omega) t.1)] at d
    omega
  obtain ⟨x,l,u,p,high⟩:=topPoint (show pop P (4*a+2) (4*a+(n+1))≠0 by omega)
  have d :=popDrop (Q:=cut a c P x) l u p (by
    intro z b g;exact and_congr_right fun _=>by unfold D;omega)
  refine ⟨x,l,by omega,p,by omega,?_⟩
  intro j l' u'
  by_cases v : D a c (3*a+j) x
  · exact .inl v
  right;left
  unfold D at v
  rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
    pop0 (l:=4*a+j) (by intro z b g t;exact high _ (by omega) g t.1)] at d
  omega

#print axioms edgePick

end
end Screen.Coast.Narrow.Shore
