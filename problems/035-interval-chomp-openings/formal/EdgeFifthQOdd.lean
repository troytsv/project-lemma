import CoastPassRows
import EdgeFifthQBase
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Last.odd (s : Bounds a c k m) (p : Last a c k m P) (z : P (4*a))
    (l : 3≤i) (u : i≤m-3) (e : i%2=1) :
    Loss a c off (Interval.duo a c P (3*a+i) (3*a+(k+i+1))) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R : Board := fun y=>Physical.Board a c y ∧ y≤4*a ∧ y≠3*a+1 ∧ y≠3*a+i
  have g : Room a c (3*a) R := by
    refine frontRoom s.region (by omega) ⟨fun _ v=>v.1,?_,?_⟩
    · intro x l v;exact ⟨v,by omega⟩
    rintro y ⟨_,v⟩ x h d
    unfold D at d;exact ⟨h,by omega⟩
  have q (j) (h : j<a) : R (3*a+j) ↔ j≠1 ∧ j≠i := by
    unfold R
    rw [and_iff_right (fullAfter s.region (by omega : 2*a≤3*a) _)]
    omega
  have r : Y.Core a c m i R :=
    ⟨g,by omega,by omega,q,⟨p.f.ok.1 _ z,by omega⟩,fun _ v=>v.2.1⟩
  have matchP (y) : P y ↔ R y ∧ y≠3*a+(k+m) ∨ y=3*a+i := by
    by_cases low : y<3*a
    · refine ⟨fun h=>.inl ⟨⟨p.f.ok.1 _ h,by omega⟩,by omega⟩,?_⟩
      rintro (⟨h,_⟩|h)
      · exact CoastPass.lowFull s.toSize p.f _ low h.1
      omega
    by_cases high : 4*a≤y
    · unfold R; constructor
      · intro h;exact .inl ⟨⟨p.f.ok.1 _ h,by have :=p.cap _ h;omega⟩,by omega⟩
      rintro (⟨⟨_,h⟩,_⟩|h)
      · rwa [show y=4*a by omega]
      omega
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤y)
    rw [p.q _ (by omega),q _ (by omega)]
    simp only [z,or_true,and_true];omega
  have ans := Y.exit s.toSize s.e s.w s.l r (by omega) (.inr rfl)
  rw [Y.aim,ite_eq_right (by omega : ¬i%2=0)] at ans
  have eq : Interval.duo a c P (3*a+i) (3*a+(k+i+1))=
      Interval.duo a c R (3*a+k+m) (3*a+(k+i+1)) := by
    funext y;apply propext
    unfold Interval.duo cut D
    rw [matchP]
    constructor
    · rintro ⟨⟨(⟨h,g⟩|g),d⟩,v⟩
      · exact ⟨⟨h,by have :=r.stop _ h;omega⟩,v⟩
      omega
    rintro ⟨⟨h,d⟩,v⟩
    exact ⟨⟨.inl ⟨h,by omega⟩,by have :=h.2;omega⟩,v⟩
  rw [eq];exact ans
#print axioms Last.odd
end
end Screen.DuoPass.EdgeFifth
