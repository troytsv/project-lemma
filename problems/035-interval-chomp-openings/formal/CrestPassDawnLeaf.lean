import CrestPassDawnOdd
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem leaf (s : Bounds a c k m) (h : Rail a c k P) (d : hs a P%2=1)
    (cap : ∀ x, P x → x≤4*a+1) (pk : P (3*a+(k-1)))
    (few : pop (hole a P) (m+1) (k+1)≤1)
    (stop : ¬Loss a c off (cut a c P (3*a+1))) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have qa (i) (l : 2≤i) (u : i<a) (p : P (3*a+i)) : Answer a c P (3*a+i) (4*a+1) := by
    let T:=duo a c P (3*a+i) (4*a+1)
    have b:=h.trim s (by omega : 3*a+2≤3*a+i) (by omega) (.inl (by omega))
    have f:=kept s.toSize h.f (x:=3*a+i) (y:=4*a+1) (by omega) (by omega)
    have a₀ : T (3*a) := ⟨b.q0,by unfold D;omega⟩
    have a₁ : T (3*a+1) := ⟨b.q1,by unfold D;omega⟩
    have z : hs a T%2=0 := by
      unfold T duo;rw [extra (by omega),h.holes s (by omega) u p];omega
    refine ⟨p,b.tip,Narrow.bare s f a₀ ?_ (.inl a₁) z ?_⟩
    · intro y r;have :=cap _ r.1.1;have :=r.2;unfold D at this;omega
    by_cases g : m<i ∧ i≤k
    · have b:=popDrop (P:=hole a T) (Q:=hole a P) (by omega : m+1≤i)
        (by omega : i<k+1) (fun t=>t.1.2 (.inl rfl)) (by
          intro y l v;unfold CrestPass.hole
          rw [show T (3*a+y) ↔ P (3*a+y) ∧ y≠i by
            unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega]
          by_cases e : y=i
          · subst y;simp [p]
          rw [and_iff_left e,and_iff_left e])
      change pop (hole a T) _ _ ≤ 2
      omega
    rw [popEq (Q:=hole a P) (by
      intro y l v;unfold CrestPass.hole;apply not_congr
      rw [duo_eq,and_iff_left (by unfold Gone D;omega)])]
    omega
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,g⟩
  by_cases l : x≤3*a
  · exact allLow s h.f h.q0 h.q1 pk _ l ⟨p,g⟩
  by_cases d : 4*a≤x
  · have u:=cap _ p;have b:=h.top _ p d
    rw [show x=4*a+1 by omega] at g p
    exact ((qa _ (by omega) (by omega) pk).flip (by unfold D;omega)).reject ⟨p,g⟩
  by_cases b : x=3*a+1
  · subst x;exact stop g
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  exact (qa _ (by omega) (by omega) p).reject ⟨p,g⟩

#print axioms leaf
end Dawn

end
end Screen.DuoPass.FifthHigh
