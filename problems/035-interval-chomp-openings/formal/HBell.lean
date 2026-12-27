import HBridge
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem pivotWin (g : FieldG a c r d m s) (f : FullZ a c d m P) :
    goodAt a c (clue a m) P a ↔ bell d m (shiftZ a d m P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have v := f.after g
  rw [goodAt,and_iff_right f.pivot,bell,earlyCount g (by omega),earlyCount g (by omega),
    earlyBit g (by omega),show a+m+1+(d-m)=a+d+1 by omega,
    show a+m+1+(d+1)=2*a-m+2 by omega]
  constructor
  · intro w
    have t := v.required g (f.rest g) w
    refine ⟨t.odd,?_,(bankLoss g t).mp w,t.high _ (by omega) (by omega)⟩
    intro j l h q; exact t.hole _ (by omega) (by omega) ((earlyBit g (by omega)).mp q)
  rintro ⟨o,z,e,p⟩
  refine (bankLoss g ⟨v,o,?_,?_⟩).mpr e
  · intro y l h q
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a+m+1≤y by omega)
    exact z j (by omega) (by omega) ((earlyBit g (by omega)).mpr q)
  intro y l h
  by_cases n : y=2*a-m+2
  · exact n.symm ▸ p
  exact f.rest g _ (by omega) h

theorem FullZ.parity (g : FieldG a c r d m s) (f : FullZ a c d m P) : Rn d m P%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold Rn; rw [popfull (fun j l u=>f.ringLive g ⟨l,u⟩)]; omega

theorem FullZ.tip (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (l : 3≤i) (u : i≤m-2) : spanT a m i P=m := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold spanT
  rw [popfull (fun _ v w=>f.long g (by omega) (by omega))]; omega

theorem FullZ.noX (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (h : i<m) : ¬goodAt a c (clue a m) P i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.parity g
  rw [xMoves g (f.head g) h,choiceX]
  rintro ⟨⟨_,o,p⟩|⟨q,_⟩,t⟩
  · split at p
    · omega
    rw [f.tip g (by omega) (by omega)] at t; omega
  exact q f.pivot

theorem FullZ.noR (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (h : ring d m x) : ¬goodAt a c (clue a m) P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := h.1; have := h.2
  have u := (crownMove g (f.head g) (x:=x) (by omega)).mpr (by omega)
  intro w; apply (recursion.mp w.2).2
  refine ⟨1,(oddX g u ⟨f.pivot,by unfold D; omega⟩ (by omega) (by decide : 1%2=1)).mpr ⟨?_,?_⟩⟩
  · have := Rdrop g w.1 h; have := f.parity g; rw [ite_eq_left rfl]; omega
  unfold spanT
  rw [pop0 (by intro j l v q; exact q.2 (rowsForce g (i:=1) (by omega) h ⟨l,v⟩))]

end
end EvenH
