import HBList
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem field (hc : 8≤c) (w : 4*c≤a+4) (u : a%2=0) (v : c%2=0) :
    FieldG a c (a+1-c) (a+2-2*c) (c-1) (a-2*c) := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> omega

theorem slideFront (U : Board) (f : Front a c P (b+t) Q)
    (h : ∀ j, U j → P (b+j)) : Front a c U t (slide b U Q) := by
  refine ⟨fun _ p=>p.1,fun j l w=>⟨w,f.2.1 _ (by omega) (h j w)⟩,?_⟩
  intro y p x l d
  exact ⟨l,f.2.2 _ p.2 _ (h x l) (by unfold D at *; omega)⟩

theorem localFirst (g : Frame a c r d) :
    Local a c off (Physical.Board a c) (4*a-c) (deck a d) (triple a) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have t := EvenBase.projection g.grid
  rw [g.board,show 3*a+(r-1)=4*a-c by omega] at t
  exact t

theorem moveFirst (g : Frame a c r d) (f : Front a c (Physical.Board a c) (4*a-c+t) P)
    (h : a≤t) : goodAt a c off P x ↔
      ∃ j, x=4*a-c+j ∧ goodAt a c (triple a) (slide (4*a-c) (deck a d) P) j := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have u : Frozen a c (Physical.Board a c) (4*a-c) (deck a d) P := by
    refine ⟨⟨f.1,fun i e v=> f.2.1 _ (by omega) v,f.2.2⟩,?_⟩
    intro y v n
    apply f.2.1 _ _ v
    apply Nat.lt_of_not_ge
    intro k; exact n ⟨y-(4*a-c),.inr (by omega),by omega⟩
  have b := slideFront (deck a d) f (fun j _=>fullAfter g.grid.region (by omega) j)
  exact ((localFirst g).gate (fun _ l=>.inr (by omega))).moves u
    (fun w=>w.1 (b.2.1 _ (by omega) (.inr (by omega))))

theorem ruleA (g : FieldG a c r d m s) (k : AllB a c d s P) (u : x<a) :
    goodAt a c (triple a) P x ↔ x=a-2 ∧ cs a P (r-2) (a-2)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have seen : Seen a c r d m P :=
    ⟨k.front,fun j _ h=>k.full _ h,fun j h=>k.full _ (by omega),by
      intro i u o; unfold cs; rw [popfull (fun j _ h=> k.strip j (by omega))]; omega⟩
  have eq (x) (l : x≤a) : bs a P 0 x=x := by
    unfold bs; rw [popfull (fun j _ h=>k.full j (by omega))]; omega
  rw [seen.test g u,winRule,eq _ (by omega),eq _ (by omega)]
  refine ⟨?_,fun q=>.inl ⟨q.1,by omega,q.2⟩⟩
  rintro (⟨l,_,t⟩|⟨h,l,e,t⟩)
  · exact ⟨l,t⟩
  unfold cs at t
  rw [popfull (fun j _ v=>k.strip j (by omega))] at t; omega

end
end EvenH
