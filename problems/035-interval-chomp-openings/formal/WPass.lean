import WPath
import CPass
namespace Current.Wide
noncomputable section
open Pins Watch Interval
variable {key : Key} {p : Page} {f : Sheet} {a c s z n : Nat}
         {J : Mark} {P A : Pos} {l : List Ink}

theorem verify (r : Paper key p f z l) (w : reaches p ⟨s,z,z,z,z⟩)
    (y0 : has f ⟨s,0,0,0⟩) (b : key branch=0) (o : List.Pairwise (compareAt (D a c)) l)
    (k : fills A l) (t : ∀ x, A x → x<n)
    (alarmOK : ∀ Q, (∀ x, Q x → P x) → (bell.yes (listen key Q l 0)=true ↔ J Q))
    (target : ∀ i∈l, matchAt P i) (h : within a c A P) : Loss a c J P := by
  obtain ⟨u,cert,truth,lit,yes⟩ := r
  have activeOK : ∀ x, active u x ↔ A x := by
    intro x; rw [k]
    constructor
    · rintro ⟨v,g,d,c⟩
      obtain ⟨i,m,_,f⟩ := found lit g d
      exact ⟨i,m,c.trans f⟩
    rintro ⟨i,m,rfl⟩
    exact placed lit m
  have ord := inOrder lit o
  apply (resolve (S:=fun Q=>within a c A Q ∧ ∀ x, Q x → P x) (b:=n) (F:=accepts u z) (J:=J) ?_ ?_ ?_ ⟨h,fun _ v=>v⟩).mp (yes _ target)
  · exact fun Q ⟨e,_⟩ x v=>t x (e.1 x v)
  · intro Q ⟨e,sub⟩ x _
    refine ⟨?_,fun i v=>sub i v.1⟩
    refine ⟨fun i v=>e.1 _ v.1,?_⟩
    intro i j m y d
    exact ⟨e.2 i j m y.1 d,fun g=>y.2 (by unfold D at *;omega)⟩
  intro Q ⟨e,sub⟩
  have down0 : down (D a c) u Q := fun i j g _ y d=>e.2 i j ((activeOK i).mp g) y d
  have a0 := Watch.entry truth y0 ord down0
  rw [scanned lit b,alarmOK Q sub] at a0
  rw [test cert w (fun _=>Or.inl rfl) ord Q,a0]
  apply not_congr
  refine or_congr Iff.rfl (exists_congr fun x=>?_)
  constructor
  · exact fun m=>m.2
  exact fun m=>⟨(activeOK _).mpr (e.1 _ m.1),m⟩
#print axioms verify
end

end Current.Wide

