import TinyEightLowView
namespace Interval.Eight.Rock
open Cube
noncomputable section
variable {a g i j k l m n r x y z b d : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000


theorem slot (a i k:Nat) :
    (k<i ∧ site a i k=k) ∨
    (i≤k ∧ k<i+6 ∧ site a i k=a-6+k) ∨
    (i+6≤k ∧ site a i k=2*a-13+k) := by
  unfold site;split <;> first | omega | split <;> omega

theorem location (lo:31≤a) (h:i≤6) (l:j<13) (u:k<13) :
    ¬D a 8 (site a i j) (site a i k) ↔
      k≠j ∧ (k<fromBit i j ∨ fromBit i j + lenBit i j≤k) := by
  have :=slot a i j;have :=slot a i k
  unfold D fromBit lenBit
  split <;> omega

def update (i z j:Nat) := drop (drop z i 1) (6+i) (j-i)

theorem update_ok (s:z<2^13) (l:i<j) (u:j≤6) :
    update i z j<2^13 ∧ ∀ k, ((update i z j).testBit k ↔ z.testBit k ∧
    k≠i ∧ (k<6+i ∨ 6+j≤k)) := by
  have t:=wipes 0 s (b:=i) (k:=1) (by omega)
  have w:=wipes 0 t.2.1 (b:=6+i) (k:=j-i) (by omega)
  refine ⟨w.2.1,?_⟩
  intro k
  rw [update,w.2.2 k,t.2.2 k]
  by_cases h:z.testBit k=true <;>simp [h] <;> omega

namespace State
variable (s:State a i P z)
include s

theorem take (r:j<13) (p:z.testBit j) :
    State a i (cut a 8 P (site a i j)) (child i z j) := by
  have lo:=s.lo;have h:=s.limit
  have e:=exit h s.small r p
  refine ⟨⟨lo,s.odd,h,s.front.cutAt (Nat.zero_le _),fun _ p=>s.cap _ p.1,fun p=>s.hole p.1,?_,
    fun _ l u p=>s.gap _ l u p.1⟩,e.1,?_⟩
  · intro x l u
    exact ⟨s.middle x l u,by have :=slot a i j;unfold D;omega⟩
  intro k u
  rw [e.2 k,cut,s.bits k u,location lo h r u]

theorem next (l:i<j) (u:j≤6) (live:2^(6+j)≤z) :
    State a j (cut a 8 P j) (update i z j) := by
  have lo:=s.lo
  have opt:=update_ok s.small l u
  have fill (t) (k:i<t) (r:t≤j) : P (a-7+t):=by
    have v:=Nat.le_trans (Nat.pow_le_pow_right (by decide:0<2) (by omega:6+t≤6+j)) live
    have e:=(s.bits _ (by omega:t-1<13)).mp (s.support k (by omega) v)
    rw [show site a i (t-1)=a-7+t by have :=slot a i (t-1);omega] at e
    exact e
  refine ⟨⟨lo,s.odd,u,s.front.cutAt (Nat.zero_le _),fun _ p=>s.cap _ p.1,
    fun p=>p.2 (.inl rfl),?_,?_⟩,opt.1,?_⟩
  · intro x t r
    refine ⟨?_,by unfold D;omega⟩
    by_cases e:x≤a-7+i
    · exact s.middle x (by omega) e
    have :=fill (x-(a-7)) (by omega) (by omega)
    rwa [show a-7+(x-(a-7))=x by omega] at this
  · intro x t r p
    exact p.2 (by unfold D;omega)
  intro k r
  rw [opt.2 k,s.bits k r,cut]
  have :=slot a i k
  have :=slot a j k
  by_cases y:k=i
  · rw [show site a j k=i by omega]
    simp [y,s.hole]
  by_cases v:i<k ∧ k<j
  · have q:=fill (k+1) (by omega) (by omega)
    rw [show site a i k=a-7+(k+1) by omega,show site a j k=k by omega]
    simp [q,s.middle k (by omega) (by omega)]
    unfold D;omega
  by_cases b:6+i≤k ∧ k<6+j
  · have q:=s.gap (site a j k) (by omega) (by omega)
    simp [q];omega
  rw [show site a j k=site a i k by omega]
  apply and_congr_right
  intro _
  unfold D
  omega

theorem cases (p:P x) :
    (∃ j,j<13 ∧ x=site a i j) ∨ (i<x ∧ x≤6) ∨
    (7≤x ∧ x<a-7) ∨ (∃ j,j≤i ∧ x=cell a (6+j)) := by
  have lo:=s.lo;have h:=s.limit
  have :=s.cap x p
  have q:x≠i:=fun e=>s.hole (e ▸ p)
  by_cases v:x<i
  · exact .inl ⟨x,by omega,by rw [site,ite_eq_left v]⟩
  by_cases w:x≤6
  · exact .inr (.inl ⟨by omega,w⟩)
  by_cases b:x<a-7
  · exact .inr (.inr (.inl ⟨by omega,b⟩))
  by_cases t:x≤a-7+i
  · exact .inr (.inr (.inr ⟨x-(a-7),by omega,by unfold cell;split <;> omega⟩))
  by_cases e:x<a+i
  · exact .inl ⟨x-(a-6),by omega,by have :=slot a i (x-(a-6));omega⟩
  have u:2*a-7+i≤x:=by
    by_cases d:2*a-7+i≤x
    · exact d
    exact False.elim (s.gap x (by omega) (by omega) p)
  exact .inl ⟨x-(2*a-13),by omega,by have :=slot a i (x-(2*a-13));omega⟩

end State
#print axioms State.next
#print axioms State.take

end
end Interval.Eight.Rock
