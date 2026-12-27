import ArchGateEdge
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
abbrev Frame (a c k n : Nat) := Face a c k n (k+1) k 1 n 0
abbrev Ridge (a c k n : Nat) := Face a c k n (k+1) k 1 (n-1) 0

theorem Rail.off (h : Rail a c k n d L P) : ¬P (4*a) :=
  fun t=>Nat.lt_irrefl _ ((h.layer _ (by omega) (by omega)).mp t).1

theorem Rail.region (s : Size a c k n) (h : Rail a c k n d L P) (u : P y) :
    y<5*a ∨ 5*a+k<y ∧ y<6*a := by
  have :=s.sum;have :=s.offset;have :=s.wide
  apply Classical.byContradiction; intro l
  exact h.off (h.toReady.down s (by omega : 2*a≤4*a) u (by unfold D;omega))

theorem exit (s : Size a c k n) (h : Frame a c k n P) (w : 2*n≤k+1)
    (l : 1≤r) (u : r<n) (e : (d=k ∧ (r=1 ∨ r=2 ∨ r=n-1)) ∨
      (d=k-2 ∧ 3≤r ∧ r≤n-2)) : Edge a c k n d r (duo a c P (3*a+k+r) (3*a+d)) := by
  have :=s.sum;have :=s.offset;have :=s.big
  refine ⟨⟨⟨⟨(h.toReady.keep s (by omega)).keep s (by omega),
    fun i v g=>⟨⟨h.haveAt _ v g,by unfold D;omega⟩,by unfold D;omega⟩⟩,
    by omega,?_,?_⟩,by omega,?_⟩,?_,e⟩
  · intro y v g;unfold duo cut D;rw [h.line _ v g];omega
  · intro y v g;unfold duo cut D;rw [h.layer _ v g];omega
  · intro i v g;unfold duo cut D;rw [h.mask _ v g];omega
  intro y t
  have z:=h.region s t.1.1;have m:=t.1.2;have b:=t.2
  unfold D at m b;omega

theorem frameEarly (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Frame a c k n P) (u : x≤4*a+k) (v : x≠4*a-1) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.big
  by_cases q:x=3*a+1
  · subst x
    have g:P (4*a-1):=by
      rw [show 4*a-1=3*a+k+n by omega,h.mask _ (by omega) (by omega)];omega
    exact (h.one s o g).reject
  by_cases t:x≤3*a+k ∨ 4*a≤x
  · exact h.cover s o w (by omega) u q t (by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a+k≤x)
  let d:=if i=1 ∨ i=2 ∨ i=n-1 then k else k-2
  have z:=exit s h w (r:=i) (by omega) (by omega) (d:=d) (by unfold d;split <;>omega)
  intro b
  have d₁ : cut a c P (3*a+k+i) (3*a+d):=by
    unfold d;split <;>exact ⟨(h.line _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
  exact (Interval.recursion.mp b.2).2 ⟨_,d₁,z.loss s o w⟩
#print axioms frameEarly
end Gate
end
end Current.Wide.Arch

