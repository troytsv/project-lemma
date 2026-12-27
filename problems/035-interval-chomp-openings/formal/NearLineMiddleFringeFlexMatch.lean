import NearLineMiddleFringeReserveMax
import NearLineMiddleFringeFlexSpec
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

def Match (a r y b : Nat) (P : Board) := r≤b ∧ b<y ∧ b%2=0 ∧ P (a+b) ∧
  ∃ f : Nat → Nat, ∀ i, r≤i → i<y → P (a+i) → i%2=1 →
    r≤f i ∧ f i<i ∧ f i%2=0 ∧ P (a+f i) ∧ f i≠b ∧
    ∀ j, r≤j → j<y → P (a+j) → j%2=1 → f i=f j → i=j

theorem matchExtend (h:Match a r y b P) (d:Run P (a+y) (a+t)) :
    ∃ x,Match a r t x P :=by
  obtain ⟨m,e⟩:=d
  generalize g:a+t=v at e
  induction e generalizing t with
  | empty=>rw [show t=y by omega];exact ⟨b,h⟩
  | @skip i m e gap ih=>
    have :=e.lower
    obtain ⟨x,l,u,o,p,f,k⟩:=ih (t:=t-1) (by omega)
    have q : ∀ j,j<t → P (a+j) → j<t-1 :=by
      intro j v w
      have :a+j≠i:=fun n=>gap (n ▸ w)
      omega
    refine ⟨x,l,by omega,o,p,f,?_⟩
    intro j b d m n
    obtain ⟨l,u,o,p,t,i⟩:=k _ b (q _ d m) m n
    exact ⟨l,u,o,p,t,fun _ b h p=>i _ b (q _ h p) p⟩
  | @take i d m e _ _ _ p q ih=>
    have :=e.lower
    obtain ⟨x,l,u,o,w,f,k⟩:=ih (t:=t-2) (by omega)
    let g:Nat→Nat:=fun j=>if j<t-2 then f j else if (t-2)%2=0 then t-2 else x
    have eq : ∀ j,j<t-2 → g j=f j:=by intro j b;unfold g;rw [ite_eq_left b]
    let v:=if (t-2)%2=0 then x else t-1
    have ext : ∀ j,r≤j → j<t → P (a+j) → j%2=1 →
        r≤g j ∧ g j<j ∧ g j%2=0 ∧ P (a+g j) ∧ g j≠v ∧
        (j<t-2 → g j≠x) ∧ (t-2≤j → g j=x ∨ g j=t-2) :=by
      intro j jl jh jp jo
      by_cases b:j<t-2
      · obtain ⟨a',b',c',d',e',_⟩:=k _ jl b jp jo
        rw [eq j b]
        exact ⟨a',b',c',d',by unfold v;split <;> omega,fun _=>e',by omega⟩
      have p':P (a+(t-2)):=by rwa [show a+(t-2)=i by omega]
      by_cases h:(t-2)%2=0
      · rw [show g j=t-2 by unfold g;rw [ite_eq_right b,ite_eq_left h]]
        exact ⟨by omega,by omega,h,p',by unfold v;rw [ite_eq_left h];omega,by omega,by omega⟩
      rw [show g j=x by unfold g;rw [ite_eq_right b,ite_eq_right h]]
      exact ⟨l,by omega,o,w,by unfold v;rw [ite_eq_right h];omega,by omega,by omega⟩
    refine ⟨v,?_,?_,?_,?_,g,?_⟩
    · unfold v;split <;> omega
    · unfold v;split <;> omega
    · unfold v;split <;> omega
    · unfold v;split
      · exact w
      rw [show a+(t-1)=i+1 by omega];exact q
    intro j b d p n
    obtain ⟨l',u',o',w',v',a',b'⟩:=ext _ b d p n
    refine ⟨l',u',o',w',v',?_⟩
    intro z l d y o h
    obtain ⟨_,u'',_,_,_,a'',b''⟩:=ext _ l d y o
    by_cases D:j<t-2
    · by_cases E:z<t-2
      · rw [eq _ D,eq _ E] at h
        exact (k _ b D p n).2.2.2.2.2 _ l E y o h
      have :=a' D;have :=b'' (by omega);omega
    by_cases E:z<t-2
    · have :=a'' E;have :=b' (by omega);omega
    omega

end Flex
end
end NearPass.Index
