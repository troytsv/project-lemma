import TinyEightActive
namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 900000
variable {a g j x y z : Nat} {P : Board}

theorem lower (lo:31≤a) (o:a%2=1) (b:BaseRow a g j P)
    (roof:∀ x,P x→x<a+j) : Loss a 8 (mark a g) P := by
  refine .all (clear lo b.toBase (.inl b.all)) ?_
  intro x p
  by_cases i:x<a
  · exact b.playT lo o p i
  by_cases x2:x=a+2
  · subst x; exact b.playTwo lo o
  by_cases r:x=a+1 ∨ x=a+3
  · exact b.playOdd lo o r
  exact b.playEdge lo o p (by omega) (roof _ p) (.inr roof)

structure Target (a g j:Nat) (P:Board) : Prop extends BaseRow a g j P where
  seven : P (a+6) ∧ P (a+7)
  upper : pop P (2*a+(j-7)) (2*a+j)%2=0

theorem Target.pivot (lo:31≤a) (o:a%2=1) (b:Target a g j P) (p:P x)
    (i:a+6≤x) (t:x<a+j) : Play a 8 (mark a g) true (cut a 8 P x) := by
  have l:=b.start
  obtain ⟨y,l,r,v,ne⟩:∃ y,a+6≤y ∧ y≤a+7 ∧ P y ∧ x≠y:=by
    by_cases q:x=a+6
    · exact ⟨a+7,by omega,by omega,b.seven.2,by omega⟩
    exact ⟨a+6,by omega,by omega,b.seven.1,q⟩
  have s:=b.toBulk.step lo (by omega) (by omega) t (by omega) p v ne
    (.inr (.inr (.inl ⟨by omega,r⟩)))
  refine .pick s.legal (lower lo o ⟨s.next.toBulk,?_⟩ s.next.roof)
  intro z q
  exact (s.low _ (by omega)).mpr ⟨b.all _ q,by omega⟩

theorem Target.fall (lo:31≤a) (b:Target a g j P) (p:P x) (i:2*a+(j-7)≤x)
    (t:x<2*a+j) : ∃ y,cut a 8 P x y ∧ Target a g j (duo a 8 P x y) ∧
      pop (duo a 8 P x y) (2*a+(j-7)) (2*a+j)<pop P (2*a+(j-7)) (2*a+j) := by
  have l:=b.start
  have u:=b.stop
  obtain ⟨y,L,U,r,ne⟩:=popOther i t p b.upper
  have keep:cut a 8 P x y:=⟨r,by unfold D;omega⟩
  have first:=popDrop (Q:=cut a 8 P x) i t p (by
    intro z s v;rw [cut];apply and_congr_right;intro _;unfold D;omega)
  have next:=popDrop (Q:=duo a 8 P x y) L U keep (by
    intro z s v;rw [duo,cut];apply and_congr_right;intro _;unfold D;omega)
  have low:∀ z,z<a+j→(duo a 8 P x y z↔P z):=by
    intro z h;unfold duo cut D
    by_cases e:P z <;> simp [e] <;> omega
  have h:=b.upper
  refine ⟨y,keep,?_,by omega⟩
  refine ⟨⟨⟨⟨b.mode,l,u,?_⟩,fun z p=>b.cap z p.1.1,?_⟩,?_⟩,?_,by omega⟩
  · intro z t
    rw [low _ (by omega),b.row _ t]
  · rw [popEq (fun z _ t=>low z t)]
    exact b.even
  · exact fun z t=>(low _ (by omega)).mpr (b.all _ t)
  exact ⟨(low _ (by omega)).mpr b.seven.1,(low _ (by omega)).mpr b.seven.2⟩

theorem losing (lo:31≤a) (o:a%2=1) (b:Target a g j P) : Loss a 8 (mark a g) P := by
  induction s:pop P (2*a+(j-7)) (2*a+j) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    refine .all (clear lo b.toBase (.inl b.all)) ?_
    intro x p
    by_cases i:x<a
    · exact b.toBaseRow.playT lo o p i
    rcases b.cap _ p with t|⟨u,v⟩
    · by_cases x2:x=a+2
      · subst x;exact b.toBaseRow.playTwo lo o
      by_cases r:x=a+1 ∨ x=a+3
      · exact b.toBaseRow.playOdd lo o r
      by_cases l:a+6≤x
      · exact b.pivot lo o p l t
      exact b.toBaseRow.playEdge lo o p (by omega) t (.inl (by omega))
    obtain ⟨y,r,h,d⟩:=b.fall lo p u v
    exact .pick r (ih _ (s ▸ d) h rfl)

#print axioms losing
end Interval.Eight.Regular
