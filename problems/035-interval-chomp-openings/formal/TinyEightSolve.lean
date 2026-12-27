import TinyEightSpatial

namespace Interval.Eight.Cube
open JournalSix
variable {a w m : Nat} {P : Board} {J : Mark}

theorem solve (lo:31≤a) (l:6≤w) (h:w≤a-7) (A:Nat → Nat → Nat → Prop)
    (step:∀ {Q n}, View a Q n → let e:=pop Q 6 w; let f:=pop Q w (a-7)
          A e f n ↔ ¬J Q ∧
          ¬(0<e ∧ A (e-1) f n) ∧ ¬(0<f ∧ A e (f-1) n) ∧
          ¬∃ i, i<19 ∧ n.testBit i ∧ A e f (child n i))
    (cap:Roof a P) (v:View a P m) :
    Loss a 8 J P ↔ A (pop P 6 w) (pop P w (a-7)) m := by
  induction s : count P (a+6) using Nat.strongRecOn generalizing P m with
  | ind k ih =>
    have next : ∀ {x r}, P x → View a (cut a 8 P x) r →
        (Loss a 8 J (cut a 8 P x) ↔ A (pop (cut a 8 P x) 6 w) (pop (cut a 8 P x) w (a-7)) r) :=
      fun {x r} p u => ih _ (s ▸ dropSize a 8 p _ (cap _ p)) (fun y t=>cap _ t.1) u rfl
    have first : ∀ {x}, P x → 6≤x → x<w →
        (Loss a 8 J (cut a 8 P x) ↔ A (pop P 6 w-1) (pop P w (a-7)) m) ∧ 0<pop P 6 w := by
      intro x p i j
      have d:=popDrop (Q:=cut a 8 P x) i j p (by
        intro z g b;rw [cut];apply and_congr_right;intro _;unfold D;omega)
      have e : pop (cut a 8 P x) w (a-7) = pop P w (a-7) :=
        popEq (fun z g b=>and_iff_left (by unfold D;omega))
      rw [next p (v.center lo i (by omega)),e,show pop (cut a 8 P x) 6 w=pop P 6 w-1 by omega]
      exact ⟨Iff.rfl,by omega⟩
    have last : ∀ {x}, P x → w≤x → x<a-7 →
        (Loss a 8 J (cut a 8 P x) ↔ A (pop P 6 w) (pop P w (a-7)-1) m) ∧ 0<pop P w (a-7) := by
      intro x p i j
      have d:=popDrop (Q:=cut a 8 P x) i j p (by
        intro z g b;rw [cut];apply and_congr_right;intro _;unfold D;omega)
      have e : pop (cut a 8 P x) 6 w = pop P 6 w :=
        popEq (fun z g b=>and_iff_left (by unfold D;omega))
      rw [next p (v.center lo (by omega) j),e,
        show pop (cut a 8 P x) w (a-7)=pop P w (a-7)-1 by omega]
      exact ⟨Iff.rfl,by omega⟩
    have edge : ∀ {i}, i<19 → m.testBit i →
        (Loss a 8 J (cut a 8 P (cell a i)) ↔ A (pop P 6 w) (pop P w (a-7)) (child m i)) := by
      intro i u b
      rw [next ((v.read _ u).mp b) (v.hit lo u b)]
      have d : ∀ r s,6≤r→s≤a-7→pop (cut a 8 P (cell a i)) r s=pop P r s := by
        intro r t g k;apply popEq
        intro z q n;apply and_iff_left;unfold D cell;split <;> omega
      rw [d _ _ (by omega) h,d _ _ l (by omega)]
    have play:=step v
    dsimp only at play
    rw [recursion,play]
    apply and_congr_right
    intro _
    constructor
    · intro bad
      refine ⟨?_,?_,?_⟩
      · rintro ⟨b,t⟩
        obtain ⟨x,i,j,p⟩:=popPoint (Nat.ne_of_gt b)
        exact bad ⟨x,p,(first p i j).1.mpr t⟩
      · rintro ⟨b,t⟩
        obtain ⟨x,i,j,p⟩:=popPoint (Nat.ne_of_gt b)
        exact bad ⟨x,p,(last p i j).1.mpr t⟩
      rintro ⟨i,u,b,t⟩
      exact bad ⟨_,(v.read _ u).mp b,(edge u b).mpr t⟩
    rintro ⟨b,t,g⟩ ⟨x,p,r⟩
    have u:=cap x p
    by_cases q:6≤x ∧ x<a-7
    · by_cases d:x<w
      · have y:=first p q.1 d
        exact b ⟨y.2,y.1.mp r⟩
      have y:=last p (by omega) q.2
      exact t ⟨y.2,y.1.mp r⟩
    have eq:∃ i,i<19 ∧ x=cell a i := by
      by_cases j:x<6
      · exact ⟨x,by omega,by simp [cell,j]⟩
      exact ⟨x-(a-13),by omega,by unfold cell;split <;> omega⟩
    obtain ⟨i,f,rfl⟩:=eq
    have active:=(v.read _ f).mpr p
    exact g ⟨i,f,active,(edge f active).mp r⟩

end Interval.Eight.Cube
