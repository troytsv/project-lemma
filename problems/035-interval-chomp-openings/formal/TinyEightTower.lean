import TinyEightTowerEarly
import EightHeadTower
namespace Interval.Eight.Tower
open Cube JournalSix
noncomputable section
set_option maxHeartbeats 1300000
variable {a g w s t i : Nat} {P:Board}

theorem kind_lt (h:Shape a P s) : s<8 := by
  obtain ⟨_,_,rfl⟩:=h
  unfold kind
  repeat' first|omega|split

theorem kind_info (n t:Nat) (g:Nat) :
    chainMask g 0 (toChain (kind n t)) = Chain.stable g 0 (n%2) (t%2) := by
  have e:(n%2=0 ∧ toChain (kind n t)=0) ∨
      (n%2=1 ∧ ((t%2=0 ∧ toChain (kind n t)=2) ∨ (t%2=1 ∧ toChain (kind n t)=1))) := by
    unfold toChain kind
    repeat' first|omega|split
  rcases e with ⟨r,d⟩|⟨r,⟨u,d⟩|⟨u,d⟩⟩
  · rw [r,d];rfl
  · rw [r,u,d];rfl
  rw [r,u,d];rfl

theorem Row.empty (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4)
    (b:Row a P w) (h:Shape a P s) (u:w<8192) :
    Loss a 8 (Regular.mark a g) P ↔ (table g s).testBit w := by
  rw [flat hg (kind_lt h) u]
  obtain ⟨t,f,rfl⟩:=h
  have cap:∀ y,P y→y<2*a-7:=by
    intro y p
    by_cases e:y<2*a-7
    · exact e
    have l:=b.cap _ p
    have z:=b.read (13+(y-(2*a-7))) (by omega)
    rw [pt,ite_eq_right (by omega),show 2*a-7+(13+(y-(2*a-7))-13)=y by omega] at z
    have r:=z.mpr p
    have:=Nat.ge_two_pow_of_testBit r
    have:=Nat.pow_le_pow_right (by decide:0<2) (by omega:13≤13+(y-(2*a-7)))
    omega
  have st:4≤Chain.west a g P:=by
    unfold Chain.west Chain.edge
    rw [popfull (fun y _ d=>b.full y (by split at d <;>omega))];split <;>omega
  rw [Chain.major lo hg b.front (fun y l=>b.full y (by omega)) cap (b.view lo) f st,
    popfull (fun y _ r=>b.full y r),show (a-7-6)%2=0 by omega,kind_info,
    show viewKey 6 w/64=w by rw [viewKey,show frontBits 6=63 by decide];omega]

theorem loss (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (b:Row a P w) (h:Shape a P s) :
    Loss a 8 (Regular.mark a g) P ↔ (table g s).testBit w := by
  have c:=center lo o hg
  induction n : count P (2*a) using Nat.strongRecOn generalizing P w s with
  | ind n ih =>
    by_cases d:w<8192
    · exact b.empty lo o hg h d
    have sub : ∀ {x v t}, P x → Row a (cut a 8 P x) v → Shape a (cut a 8 P x) t →
        (Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔ (table g t).testBit v) :=
      fun p u z=>ih _ (n ▸ dropSize a 8 p _ (b.cap _ p)) u z rfl
    have side : ∀ i, i<20 → w.testBit i →
        (Loss a 8 (Regular.mark a g) (cut a 8 P (pt a i)) ↔ (table g s).testBit (fall w i)) :=
      fun i l p=> sub ((b.read i l).mp p) (b.drop lo l p) (b.side lo h l)
    have active:=b.active lo (by omega)
    have reject:=denied hg (kind_lt h) active b.small
    have current:termsWin g s w ↔
        (Regular.mark a g P ∨ ∃ i,i<7 ∧ Loss a 8 (Regular.mark a g) (cut a 8 P i)) ∨
        ∃ i,i<20 ∧ w.testBit i ∧ (table g s).testBit (fall w i) := by
      rw [termsWin,plain,Nat.testBit_or,Bool.or_eq_true,b.noLight lo hg,some_eq]
      exact or_congr (or_congr Iff.rfl (exists_congr fun _=>and_congr_right fun l=>
        b.start lo o hg (by omega))) Iff.rfl
    rw [recursion]
    constructor
    · rintro ⟨dark,none⟩
      apply (reject _ (.inl rfl)).mpr
      rw [lower_ok b.small,current]
      rintro (( ((mark|⟨i,l,p⟩)|⟨j,l,p,q⟩)|⟨q,l,p⟩ )|z)
      · exact dark mark
      · exact none ⟨i,b.full _ (by omega),p⟩
      · exact none ⟨_,(b.read _ l).mp p,(side _ l p).mpr q⟩
      · obtain ⟨x,_,u,v⟩:=c.needed b h q l
        exact none ⟨x,b.full _ u,v.mpr p⟩
      obtain ⟨x,l,u,p,t,r,v⟩:=c.drop b h z.1
      exact none ⟨x,p,(sub p (b.mid lo l u) v).mpr (z.2 t r)⟩
    intro win
    have z:=(reject _ (.inr rfl)).mp win
    rw [upper_ok b.small,current] at z
    refine ⟨fun m=>z (.inl (.inl (.inl (.inl m)))),?_⟩
    rintro ⟨x,p,f⟩
    have:=b.cap _ p
    by_cases r:x<7
    · exact z (.inl (.inl (.inl (.inr ⟨_,r,f⟩))))
    by_cases u:x<a-7
    · obtain ⟨q,d,k⟩:=c.near b h x (by omega) u
      exact z (.inl (.inr ⟨q,d,k.mp f⟩))
    by_cases v:a+6≤x ∧ x<2*a-7
    · obtain ⟨t,d,k⟩:=c.far b h x v.1 v.2 p
      exact z (.inr ⟨t,d,(sub p (b.mid lo v.1 v.2) k).mp f⟩)
    have e:∃ j,j<20 ∧ x=pt a j:=by
      by_cases r:x<a+6
      · exact ⟨x-(a-7),by omega,by unfold pt;split <;>omega⟩
      exact ⟨13+(x-(2*a-7)),by omega,by unfold pt;split <;>omega⟩
    obtain ⟨j,l,rfl⟩:=e
    have a':=(b.read j l).mpr p
    exact z (.inl (.inl (.inr ⟨j,l,a',(side j l a').mp f⟩)))
#print axioms loss
end
end Interval.Eight.Tower
