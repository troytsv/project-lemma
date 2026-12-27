import NearLineMiddleSwitchUpper
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem OddHigh.shell (s : Size a c) (u : OddHigh a c q v P)
    (l : a≤x) (b : x<a+(c-2)) (e : x%2=a%2) :
    Band.pair a c P x (2*a-1) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have p := (u.row _ l (by omega)).mpr (by omega)
  have r := (u.mid s).last s
  refine both p r.1 (by omega) (by omega) (by omega) ?_
  rw [u.same s]
  exact shellLaw s (common s).high ((u.mid s).shell s l b ⟨p,by omega⟩ e)

def RowReady (a c : Nat) := ∀ {q v P x},OddHigh a c q v P →
  a+(c-2)<x → x<a+(c-1+q) → P x → ¬Loss a c off (cut a c P x)

theorem OddHigh.loss (s : Size a c) (rr : RowReady a c) (u : OddHigh a c q v P) :
    Loss a c off P := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have p0:=(u.row a (by omega) (by omega)).mpr (by omega)
  have m:=u.mid s
  have n : U a P (c-2)%2=0:=by unfold U;rw [popfull (fun _ l r=>(u.row _ l (by omega)).mpr (by omega))];omega
  have high:=Guarded.lastH s (P:=P) (m.last s).1
  have b : AFree a c P:=LowC.lowQuiet s (lowLaw s) (common s).high u.toFrame p0
    (fun _=>(u.row _ (by omega) (by omega)).mpr (by omega)) n
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,g⟩
  by_cases l : x<a
  · exact b _ l ⟨p,g⟩
  by_cases d : 2*a≤x
  · exact u.upper s p d g
  by_cases h : x<a+(c-2)
  · by_cases o : x%2=a%2
    · exact (recursion.mp g).2 ⟨_,(u.shell s (by omega) h o).1⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : a≤x)
    exact LowC.hitLow s (lowLaw s) u.toFrame n (by omega) high (m.last s).1 (by omega) p
      ((u.row _ (by omega) (by omega)).mpr (by omega))
      ((u.line _ (by omega) (by omega)).mpr (by omega))
      (.inr (by unfold T;rw [popfull (fun _ l r=>(u.line _ l (by omega)).mpr (by omega))];omega)) g
  by_cases f : x=2*a-1
  · subst x;exact (recursion.mp g).2 ⟨_,(u.shell s (Nat.le_refl a) (by omega) rfl).2⟩
  by_cases e : T a (cut a c (flat a P) x) a%2=0
  · refine done (survives (m.last s).1 (by omega) (by omega)) ?_ g
    change Loss a c off (duo a c P x (2*a-1));rw [u.same s]
    exact Mid.rail s (common s).high (common s).hall (m.lastEven s (by omega) (by omega) ⟨p,by omega⟩ e)
  obtain ⟨t,y,_⟩:=m.lastOdd s (by omega) (by omega) e
  exact rr u t y p g

#print axioms OddHigh.loss
end
end NearPass.Switch
