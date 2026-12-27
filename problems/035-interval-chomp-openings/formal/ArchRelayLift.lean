import ArchRelayReplies
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem twoTop (s : Size a c k n) (h : Roof a c k n P)
    (l : 4*a+2≤x) (r : x≤4*a+k) (p : P x)
    (u : 4*a+2≤y) (w : y≤4*a+k) (q : P y) (e : y≠x) :
    Roof a c k n (duo a c P x y) ∧
      pop (duo a c P x y) (4*a+2) (4*a+k+1)<pop P (4*a+2) (4*a+k+1) := by
  have :=s.sum;have :=s.offset
  let Q :=duo a c P x y
  have z (t) (b : t<4*a) : Q t ↔ P t :=
    ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have a₁:=popDrop (Q:=cut a c P x) l (by omega : x<4*a+k+1) p (by
    intro i a₁ a₂;unfold cut D; apply and_congr_right;intro;omega)
  have a₂:=popDrop (Q:=Q) u (by omega : y<4*a+k+1) (P:=cut a c P x)
    ⟨q,by unfold D;omega⟩ (by
      intro i a₁ a₂;unfold Q duo cut D;apply and_congr_right;intro;omega)
  have a₃:=h.roof
  refine ⟨⟨(h.toReady.keep s (by omega)).keep s (by omega),fun i v=>h.bound _ v.1.1,
    fun i a₀ b=>(z i (by omega)).mpr (h.full i a₀ b),
    (z _ (by omega)).mpr h.q0,(z _ (by omega)).mpr h.q1,?_,?_,?_⟩,?_⟩
  · rw [popEq (Q:=P) (by intro i _ b;exact z i (by omega)),h.below]
  · rw [popEq (Q:=P) (by intro i _ b;exact z i b),h.above]
  · change pop Q _ _ %2=0;omega
  change pop Q _ _ < _;omega

theorem liftRoof (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (h : Roof a c k n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  induction v : pop P (4*a+2) (4*a+k+1) using Nat.strongRecOn generalizing P with
  | ind z ih =>
    by_cases m : ∃ x, 4*a+2≤x ∧ P x
    · obtain ⟨t,u,q⟩:=m
      refine .all id ?_
      intro x p
      have b:=h.bound x p
      have z₁ : ¬P (4*a+1) := by intro v;have :=h.bound _ v;omega
      by_cases e : x≤2*a+2 ∨ x=3*a
      · exact flat s h.window f p e (fun _=>z₁)
      by_cases w : x≤2*a+k+1
      · exact replyD s h.window f (by omega) w p (h.window.d2 s u q) (.inl z₁)
      by_cases g : x<2*a+k+n
      · have j:=middle s o h.toReady (h.window.d0 s) h.q0 h.full (x:=x) (by omega) g
        exact .pick j.2.1 j.2.2
      by_cases l : x=2*a+k+n
      · exact replyN s h.window f l p
      by_cases r : x≤3*a+k
      · exact replyQ s h.window f (by omega) r p
      obtain ⟨y,l₁,u₁,q₁,d⟩:=popOther (by omega : 4*a+2≤x) (by omega : x<4*a+k+1) p h.roof
      obtain ⟨w₁,d₁⟩:=twoTop s h (by omega) (by omega) p l₁ (by omega) q₁ d
      refine .pick (x:=y) ⟨q₁,by unfold D;omega⟩ ?_
      exact ih _ (v ▸ d₁) w₁ rfl
    have eq : bare a P=P := by
      funext y;apply propext;apply and_iff_left_of_imp
      intro q
      have :=h.bound _ q
      exact Nat.lt_of_not_ge fun w=>m ⟨y,by omega,q⟩
    exact eq ▸ f _ (ground s h.window)
#print axioms liftRoof
end Relay
end
end Current.Wide.Arch



