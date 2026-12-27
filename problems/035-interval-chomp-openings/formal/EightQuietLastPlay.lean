import EightQuietLastAccept
import EightQuietLastHigh
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

def Works (J:Mark) (a K n:Nat) (P:Board) :=
    ∀ m,Seen a P m → Known K n m → Loss a 8 J P

theorem reply {start:Bool} (lo:31≤a) (law:Law a J B) (thin:Thin a J W)
    (s:Seen a P m) (v:response B W K n m w start)
    (has:start → 0<pop P (a+6) (2*a-7))
    (go:∀ x,P x → Works J a K n (cut a 8 P x)) :
    ¬Loss a 8 J P := by
  intro old
  unfold response at v
  dsimp only at v
  rw [Bool.or_eq_true] at v
  rcases v with h|v
  · exact (recursion.mp old).1 ((law.mark (s.view lo) (s.many lo)).mpr h)
  split at v
  · next small=>
      rw [Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at v
      obtain ⟨x,p,t⟩:=s.select small (v.1.imp_right (fun q=>⟨q.2,has q.1⟩))
      exact (recursion.mp old).2 ⟨_,p,go x p _ (s.step lo small t p) (found v.2)⟩
  rw [Bool.and_eq_true,decide_eq_true_eq] at v
  have h:w%32-20<6:=by omega
  exact (recursion.mp old).2 ⟨_,(s.row _ (by omega:w%32-20<a)).mpr (by omega),
    (s.low lo thin h).mpr v.2⟩

theorem solved (lo:31≤a) (o:a%2=1) (law:Law a J B)
    (thin:Thin a J W) (tab:Table B g W K n) : Works J a K n P := by
  induction r:count P (3*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    rintro _ s ⟨i,h,rfl⟩
    obtain ⟨w,ok⟩:=tab.work _ h
    rw [verified,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨none,low⟩,high⟩,other⟩:=ok
    refine recursion.mpr ⟨?_,?_⟩
    · rw [law.mark (s.view lo) (s.many lo)]
      exact fun h=>Bool.false_ne_true (none.symm.trans h)
    rintro ⟨x,p,xloss⟩
    by_cases l:x<6
    · have win:=(s.low lo thin l).mp xloss
      have h:=Jet.get low l
      rw [win] at h;contradiction
    by_cases b:x<a
    · exact s.high lo o law p (by omega) b high xloss
    obtain ⟨j,hj,t⟩:=s.locate lo (by omega) p
    have u:=Jet.get other hj
    rw [Bool.or_eq_true] at u
    rcases u with absent|u
    · simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at absent
      unfold Act at t;rw [ite_eq_right absent.1] at t
      have h:=(s.slots _ (show j<19 by omega)).mpr (t ▸ p)
      rw [absent.2] at h;contradiction
    refine reply lo law thin (s.step lo hj t p) u (by intro;contradiction) ?_ xloss
    intro y py
    have z:=s.cap _ p
    have dec:=size_down (Q:=duo a 8 P x y) (fun _ q=>q.1.1) p (fun q=>q.1.2 (.inl rfl)) (3*a) (by omega)
    exact ih _ (r ▸ dec) rfl
#print axioms solved
end
end Interval.Eight.Last

