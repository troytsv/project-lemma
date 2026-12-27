import RookEnd
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {u : Nat}
theorem Mouth.finalCase (σ : Pass a c) (s : Mouth a c r m t P) (z : Flags a m 0 1 P)
    (h : ¬top a P r) (k : t+2=m ∨ t+3=m) (n : sky a r t P%2=1) :
    failed a c σ.J P (a+(r+t)) := by
  have := s.length; have := s.away; have := s.big
  let Q := drop2 a c P (a-1) (r+t)
  have v : a-1<a := by omega
  have d : a-1≠r+t := by omega
  have g (i) : top a Q i ↔ top a P i ∧ i<r+t := by
    unfold Q; rw [s.onPair v d]
    exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,.inl (by have := t.2; omega),t.2⟩⟩
  have e : above a r Q=sky a r t P := by
    rw [above,Gap.add _ (j:=r+t) (by omega) (by omega),
      pop0 (l:=r+t) (r:=a) (fun i b _ p => by have := (g i).mp p; omega),Nat.add_zero]
    exact popEq (fun i _ l => by rw [g,and_iff_left l])
  have q := z.uBit; have w := z.vBit
  have no : ¬top a P (m-3) := fun p => by rw [bit1 p] at q; omega
  have yes : top a P (m-2) := by
    apply Classical.byContradiction; intro t; rw [bit0 t] at w; omega
  refine played.snd (i:=a-1) ?_ s.toParams s.front v (by omega) d
  refine rook σ (P:=Q) ⟨s.ready v d,s.big,k,?_,?_,by omega⟩
  · intro i b
    rw [g,and_iff_left (by omega)]
    constructor
    · intro p
      have i1 : i<m-1 := Nat.lt_of_not_ge (fun j => s.empty i j b p)
      have i2 : i≠m-3 := fun d => no (d ▸ p)
      omega
    rintro (p|⟨p,_⟩)
    · exact s.front.get (by omega)
    rwa [p]
  intro i u p
  obtain ⟨l,p1⟩ := (g i).mp p
  exact ⟨Nat.lt_of_le_of_ne u (fun z => h (z.symm ▸ l)),p1⟩

theorem inPop {l u : Nat} (p : P x) (d : l≤x) (h : x<u) : pop P l u≠0 := by
  have := popDrop (Q:=fun i => P i ∧ i≠x) d h p (fun _ _ _ => Iff.rfl)
  omega

theorem farB (σ : Pass a c) (s : Params a c r m) (h : Ready a c m P) (sz : 6≤m) (l : t<m) :
    failed a c σ.J P (a+(r+t)) := by
  let u := bit (top a P) (m-3)
  let v := bit (top a P) (m-2)
  have z : Flags a m u v P := ⟨rfl,rfl⟩
  by_cases k : corner m u v t
  · by_cases w : pop (top a P) (m-1) r≠0
    · exact z.ahead σ s h sz k w
    unfold corner at k
    have g : Mouth a c r m t P :=
      ⟨s,sz,h,fun _ b d p => w (inPop p b d),by omega,l⟩
    by_cases y : sky a r t P%2=0 ∨ top a P r
    · exact g.piers σ y
    have f : ¬top a P r := fun d => y (.inr d)
    rcases k with ⟨k,q,b⟩|⟨k,q⟩
    · apply g.finalCase σ _ f (by omega) (by omega)
      rw [q,b] at z; exact z
    rw [q] at z
    exact g.wing σ z f k
  exact z.regular σ s h l k
#print axioms farB
end
end Layers
