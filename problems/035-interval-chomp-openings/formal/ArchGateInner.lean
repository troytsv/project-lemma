import ArchGateExit
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem ridgeTop (s : Size a c k n) (h : Ridge a c k n P) :
    ¬P (4*a-1) ∧ P (4*a-2) ∧ P (3*a+k+1) := by
  have :=s.sum;have :=s.offset;have :=s.big
  rw [show 4*a-1=3*a+k+n by omega,h.mask _ (by omega) (by omega),
      show 4*a-2=3*a+k+(n-1) by omega,h.mask _ (by omega) (by omega),
      h.mask _ (by omega) (by omega)]
  omega

theorem shifted (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Ridge a c k n P) : Answer a c P (4*a-2) (3*a+k+1) := by
  have :=s.sum;have :=s.offset;have :=s.big
  let Q:=duo a c P (4*a-2) (3*a+k+1)
  obtain ⟨y,d,t⟩:=ridgeTop s h
  have e(i)(p:Q i):i≤4*a+k:=by
    have :=h.region s p.1.1;have v:=p.1.2;have u:=p.2;unfold D at v u;omega
  have q:Face a c k n (k+1) k 2 (n-2) 0 Q:=by
    refine ⟨⟨⟨(h.toReady.keep s (by omega)).keep s (by omega),
      fun i d g=>⟨⟨h.haveAt i d g,by unfold D;omega⟩,by unfold D;omega⟩⟩,
      .inl ⟨rfl,rfl⟩,?_,?_⟩,.inl ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩,?_⟩
    · intro i l v;unfold Q duo cut D;rw [h.line _ l v];omega
    · intro i l v;unfold Q duo cut D;rw [h.layer _ l v];omega
    intro i l v;unfold Q duo cut D;rw [h.mask i l v];omega
  exact ⟨d,⟨t,by unfold D;omega⟩,q.flat s o w e (fun p=>y p.1.1) (by omega)⟩

theorem ridgeInside (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Ridge a c k n P) (l : 3≤j) (u : j≤n-2) :
    Answer a c P (3*a+k+j) (2*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.big
  let Q:=cut a c P (3*a+k+j)
  have p:Room a c (3*a+n) Q:=⟨h.toReady.keep s (by omega),
    fun i d g=>⟨h.haveAt i d g,by unfold D;omega⟩⟩
  refine ⟨(h.mask j (by omega) (by omega)).mpr (by omega),turn s o w p (fun q=>h.off q.1)
    ⟨(h.layer _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
    (fun t=>(ridgeTop s h).1 t.1) l u ?_⟩
  intro i l v;unfold cut D;rw [h.mask _ (by omega) (by omega)];omega

theorem ridgeEarly (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Ridge a c k n P) (u : x≤4*a+k) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.big
  obtain ⟨b,_,q⟩:=ridgeTop s h
  by_cases z:x=3*a+1
  · subst x;exact ((h.beam s o q (by omega) (by omega) b
      (by intro i d g _;unfold D;omega)).flip (by unfold D;omega)).reject
  by_cases t:x≤3*a+k ∨ 4*a≤x
  · exact h.cover s o w (by omega) u z t (by omega)
  by_cases i:x=4*a-2
  · rw [i];exact (shifted s o w h).reject
  intro e
  have g:x≠4*a-1:=fun v=>b (v ▸ e.1)
  by_cases l:x≤3*a+k+2
  · exact (h.beam s o e.1 (by omega) (by omega) b (by intro y f d _;unfold D;omega)).reject e
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a+k≤x)
  exact (ridgeInside s o w h (j:=j) (by omega) (by omega)).reject e
#print axioms shifted
#print axioms ridgeEarly
end Gate
end
end Current.Wide.Arch

