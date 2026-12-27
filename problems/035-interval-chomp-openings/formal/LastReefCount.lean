import LastReefBlock
import LastReefZero
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable (e:Edge a c m) (p:Rest a c m P)
include e p

theorem Rest.hasFirst (r:countR m P=3) (h:countB a m P%2=0) (l:Loss a c (play a m) P) :
    ∃ j, First a m j P ∧ safe j := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  by_cases d:pop P a (a+(m-3))=0
  · have dry:∀ z,a≤z→z<a+(m-3)→¬P z:=by
      intro z lo u w
      have :=popDrop (P:=P) (Q:=fun x=>P x ∧ x≠z) lo u w (by intros;rfl)
      omega
    have cap:∀ z,P z→z<6*m+1:=by
      intro z v
      rcases p.cap z v with q|q
      · exact q
      exact False.elim (dry a (by omega) (by omega) (p.upper e q.1 v a (by omega) (by omega)))
    exact False.elim (Flat.out e ⟨p,cap,dry⟩ r h l)
  obtain ⟨x,b,u,v,n⟩:=popMin d
  have f:First a m (x-a) P:=⟨by omega,by rwa [show a+(x-a)=x by omega],
    fun i g=>n _ (by omega) (by omega)⟩
  exact ⟨x-a,f,Classical.byContradiction fun o=>p.bad e f o r l⟩

theorem Rest.higher (l:a≤x) (r:countR m P=3) :
    Rest a c m (cut a c P x) ∧ countR m (cut a c P x)=3 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  refine ⟨p.step e (by omega) (by omega),?_⟩
  exact (popEq (P:=cut a c P x) (Q:=P) (fun _ _ u=>and_iff_left (by unfold D;omega))).trans r

omit p in
theorem First.stay (v:First a m j P) (l:a≤x) (d:x≠a+j) :
    First a m j (cut a c P x) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo
  exact ⟨v.lo,⟨v.pt,by unfold D;omega⟩,fun i l r=>v.none i l r.1⟩

omit p in
theorem dropB (l:a≤x) (u:x<6*m+1) (h:P x) :
    countB a m (cut a c P x)+1=countB a m P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  exact popDrop l u h (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)

theorem Rest.chooseB (v:First a m j P) (b:countB a m P%2=0) :
    ∃ x,P x ∧ a≤x ∧ x<6*m+1 ∧ x≠a+j ∧ countT m (cut a c P x)=0 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=v.lo
  by_cases z:countT m P=0
  · obtain ⟨x,l,u,h,d⟩:=popOther (by omega) (by omega) v.pt b
    refine ⟨x,h,l,u,d,pop0 ?_⟩
    intro t l u r
    have :=popDrop (Q:=fun i=>P i ∧ i≠t) l u r.1 (by intros;rfl)
    unfold countT at z;omega
  obtain ⟨t,l,u,h⟩:=popPoint z
  have a0:=p.upper e l h a (by omega) (by omega)
  have j0:j=0:=by
    by_cases w:j=0
    · exact w
    exact False.elim (v.none 0 (by omega) a0)
  exact ⟨a+1,p.upper e l h _ (by omega) (by omega),by omega,by omega,by omega,
    pop0 fun z l u h=>h.2 (by unfold D;omega)⟩

omit p in
theorem dropT (l:9*m-2≤x) (u:x<10*m+1) (h:P x) :
    countT m (cut a c P x)+1=countT m P ∧ countB a m (cut a c P x)=countB a m P := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  exact ⟨popDrop l u h (fun _ _ _=>and_congr_right fun _=>by unfold D;omega),
    popEq (fun _ _ _=>and_iff_left (by unfold D;omega))⟩

#print axioms Rest.hasFirst
#print axioms Rest.chooseB
end
end EvenG.LastFront.Reef
