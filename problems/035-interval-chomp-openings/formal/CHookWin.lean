import CHookActive
import CHookWire
import CHookMark
import CWin
namespace Current.Hook
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
open Watch Bell

def Eligible (a p : Nat) (P : Pos) :=
  (∀ z, P z → compact a p z) ∧
  ∀ i j, compact a p i → P j → D a (p+4) i j → P i

theorem hookClassifier (q : p=4+2*n) (wide : 4*p+14≤a) (h : Eligible a p P) :
    accepts (word a p n) 3 P ↔ Loss a (p+4) (EvenCut.earlier a (p+4)) P := by
  apply resolve (S:=Eligible a p) (b:=2*a+p+2) _ _ _ h
  · intro Q e x u
    have := e.1 x u; unfold compact at this; omega
  · intro Q e x _
    refine ⟨fun z u=>e.1 _ u.1,?_⟩
    intro i j g w d
    exact ⟨e.2 i j g w.1 d,fun v=>w.2 (by unfold D at *;omega)⟩
  intro Q e
  have o := (scanWord q wide).order
  have r := certified (a:=a) (p:=p) (n:=n)
  have down0 : down (D a (p+4)) (word a p n) Q :=
    fun i j g _ v d=>e.2 i j ((activeWord q wide).mp g) v d
  have t := test r.wired start (fun j=> Or.inl (rfl : j=j)) o Q
  have b := (Watch.entry r.truth initial o down0).trans (alarmEq q (by omega))
  have u : ∀ (x : Nat) (f : Prop), (active (word a p n) x ∧ Q x ∧ f) ↔ Q x ∧ f :=
    fun x _=>⟨And.right,fun z=>⟨(activeWord q wide).mpr (e.1 _ z.1),z⟩⟩
  simp only [b,u] at t
  exact t

theorem hookAux (q : p=4+2*n) (wide : 4*p+14≤a) (ea : a%2=0) :
    EvenCut.afterTwo a (p+4) (p+2) (2*a+p-1) := by
  rw [toCompact (by omega) wide ea]
  refine (hookClassifier q wide ⟨fun _ u=>u,fun _ _ g _ _=>g⟩).mp ?_
  unfold accepts
  rw [runEq (g:=allOn)]
  · exact certified.bright
  intro t e
  by_cases k : t.d.site=true
  · have f := (activeWord q wide).mp ⟨t,e,k,rfl⟩
    simp [feed,allOn,k,f]
  simp [feed,allOn,k]

theorem hook (s : EvenCut.Size a c) :
    EvenCut.afterTwo a c (c-2) (2*a+c-5) := by
  have := s.offset;have := s.wide;have := s.cEven
  let n := c/2-4
  have q : c=4+2*n+4 := by unfold n;omega
  rw [show c-2=4+2*n+2 by omega,show 2*a+c-5=2*a+(4+2*n)-1 by omega,q]
  exact hookAux rfl (by omega) s.aEven
#print axioms hook

end
end Current.Hook
