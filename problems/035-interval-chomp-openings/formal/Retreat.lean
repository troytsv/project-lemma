import Refuge
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

def eraseLast (a r j : Nat) (P : Board) := j<r ∧ ∀ i, j<i → i<r → ¬T a P i
def eraseFirst (a r j : Nat) (P : Board) := r≤j ∧ ∀ i, r≤i → i<j → ¬T a P i
def pullB (a r c : Nat) (P : Board) (j : Nat) :=
  (eraseLast a r j P ∨ eraseFirst a r j P) ∧
  low a r (cut a c P (a+j))%2=0 ∧ high a r (cut a c P (a+j))%2=0

theorem trimB (s : Range a c r) (odd : totalB a P%2=1) :
    ∃ j, j<a ∧ T a P j ∧ pullB a r c P j := by
  have := splitB s P; have := s.wide
  by_cases g : low a r P%2=0
  · obtain ⟨j,d,k,p,z⟩ := popMin (show high a r P≠0 by omega)
    obtain ⟨u,v⟩ := hd (c:=c) s d k p
    exact ⟨_,k,p,.inr ⟨d,z⟩,by omega,by omega⟩
  obtain ⟨j,_,k,p,z⟩ := Gap.popmax (show low a r P≠0 by omega)
  obtain ⟨u,v⟩ := ld (c:=c) s k p
  exact ⟨_,by omega,p,.inl ⟨k,z⟩,by omega,by omega⟩

theorem keepSafe (s : Range a c r) (q : safe a r P) (u : j<a) (h : pullB a r c P j) :
    safe a r (cut a c P (a+j)) := by
  intro x w
  have := s.wide
  let Q := cut a c P (a+j)
  rintro ⟨l,k⟩
  have le : left a Q x=left a P x := by
    by_cases i : x≤j
    · apply popEq; intro z _ d; rw [topMove u (by omega)]; exact and_iff_left (by omega)
    obtain ⟨_,e⟩ := h.1.resolve_right (by rintro ⟨_,_⟩; omega)
    have z : left a Q x=low a r Q := by
      unfold left low
      rw [Gap.add _ (l:=0) (r:=r) (j:=x) (by omega) w,
        pop0 (l:=x) (r:=r) (by intro y b k t; exact e y (by omega) k t.1),Nat.add_zero]
    have := h.2.1; unfold Q at *; omega
  have ri : right a r Q x=right a r P x := by
    by_cases i : j<r+x
    · apply popEq; intro z d v; rw [topMove u v]; exact and_iff_left (by omega)
    obtain ⟨_,e⟩ := h.1.resolve_left (by rintro ⟨_,_⟩; omega)
    have z : right a r Q x=high a r Q := by
      unfold right high
      rw [Gap.add _ (l:=r) (r:=a) (j:=r+x) (by omega) (by omega),
        pop0 (l:=r) (r:=r+x) (by intro y b t v; exact e y b (by omega) v.1),Nat.zero_add]
    have := h.2.2; unfold Q at *; omega
  exact q x w ⟨by rw [← le]; exact l,by rw [← ri]; exact k⟩

theorem Veil.trimHead (s : Veil a c r m J) (g : first a r P b) (o : b%2=1)
    (e : b=1 → ∃ i, b<i ∧ i<m ∧ T a P i) (u : j<a)
    (h : pullB a r c P j) : refuge a r m (cut a c P (a+j)) := by
  have := s.coord; have := s.large
  let Q := cut a c P (a+j)
  have x : ∀ i, i<r → T a Q i → i<j := by
    intro i d t
    have p := (topMove u (by omega)).mp t
    rcases h.1 with ⟨k,n⟩|⟨k,n⟩
    · exact Nat.lt_of_not_ge fun z => n i (by omega) d p.1
    omega
  by_cases v : b=j
  · apply s.noSmall
    intro i k t
    have := x _ (by omega) t; have := g.le t.1; omega
  have f : first a r Q b :=
    ⟨g.1,(topMove u (by have := g.1; omega)).mpr ⟨g.2.1,v⟩,fun i l t => g.2.2 i l t.1⟩
  refine ⟨oddHead f o,.inr ⟨?_,⟨r,by omega,by omega,h.2.1⟩⟩⟩
  by_cases y : 3≤b
  · exact ⟨3,by omega,by omega,by
      rw [left,pop0 (fun i _ l => f.2.2 i (by omega))]⟩
  obtain ⟨i,k,d,t⟩ := e (by omega)
  have even := h.2.1
  have q0 : low a r Q≠1 := by unfold Q; omega
  have h0 : 0<pop (T a Q) (b+1) r := by
    have y := leftStart f
    unfold low at q0; unfold left at y
    rw [Gap.add _ (j:=b+1) (by omega) (by have := f.1; omega),y] at q0
    omega
  obtain ⟨w,l,v,p,f0⟩ := popMin (Nat.ne_of_gt h0)
  have wi : w≤i := by
    apply Nat.le_of_not_gt; intro hi
    have := x _ v p
    exact f0 i k hi ((topMove u (by omega)).mpr ⟨t,by omega⟩)
  refine ⟨w+1,by omega,by omega,?_⟩
  have y := leftStart f; unfold left at *
  rw [Gap.add _ (j:=b+1) (by omega) (by omega),y,popSingle (x:=w) l (by omega) p
    (fun z l v q => Nat.le_antisymm (by omega) (Nat.le_of_not_gt (fun d => f0 z l d q)))]

end
end Layers
