import ICalm
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Calm.weakDrop (g : Zone a c r d m s) (f : Calm a c d s P)
    (l : d-2*m≤j) (u : j<s-3) : weak a c s (cut a c P (3*a+j)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  let t := max (d-m) (j+1+j%2)
  have w : t%2=1 ∧ t≤s-3 ∧ d≤t+m ∧ t-m≤j ∧ j<t := by unfold t; omega
  have h : hcount a r s (cut a c P (3*a+j))=hcount a r s P :=
    popEq (fun z _ k=>before (by omega))
  have v : ds a (cut a c P (3*a+j)) (t-m) t+1=ds a P (t-m) t :=
    popDrop (by omega) (by omega) (f.still g l u)
      (fun z _ k=>and_congr_right fun _=>by unfold D; omega)
  refine ⟨t,by omega,(((f.near g).down g (by omega)).smallTest g (by omega)).mpr ?_⟩
  unfold smallTest
  rw [h,f.h g,bit1 ((before (by omega)).mpr (f.pin g)),ite_eq_right (by omega)]
  unfold ds at *
  rw [popfull (P:=E3 a P) (fun _ l h=>f.still g (by omega) (by omega))] at v; omega

theorem weak.block (v : weak a c s P) : ¬lose a c P := by
  obtain ⟨_,_,p⟩ := v; exact fun t=>deny t p

theorem underA.block (v : underA a c P) : ¬lose a c P := by
  obtain ⟨_,_,p⟩ := v; exact fun t=>deny t p

theorem Near.C (g : Zone a c r d m s) (b : Near a c r d s P) (u : j<s) :
    ¬lose a c (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  by_cases l : 1≤j
  · exact (b.fixedC g l u).block
  rw [show j=0 by omega,Nat.add_zero]
  have f : Near a c r d s (cut a c P (2*a)) := by
    exact ⟨⟨b.front.cutAt (by omega),fun _ l h=>(before (by omega)).mpr (b.side _ l h),
      (before (by omega)).mpr b.fixed⟩,fun y h=>(before (by omega)).mpr (b.west y h),
      fun _ l h=>⟨b.saved _ l h,by unfold D; omega⟩⟩
  exact (f.miss g (fun p=>p.2 (.inl rfl))).block

end
end Isle
