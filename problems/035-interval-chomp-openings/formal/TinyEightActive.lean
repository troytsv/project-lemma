import TinyEightGapLoss
namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 800000
variable {a g j x y z : Nat} {P : Board}

structure BaseRow (a g j:Nat) (P:Board) : Prop extends Bulk a g j P where
  all : rich a P

theorem BaseRow.playT (lo:31≤a) (o:a%2=1) (b:BaseRow a g j P)
    (p:P x) (u:x<a) : Play a 8 (mark a g) true (cut a 8 P x) := by
  have h:=b.stop
  have hg:=b.mode
  have l:=b.start
  have e:=(b.row _ u).mp p
  by_cases r:alert a g j x
  · exact flash lo b.toBase (.inl b.all) r
  unfold alert at r
  by_cases q:x=2 ∨ x=4
  · have t:=reply lo o b.toBase (d:=2) (y:=2) (z:=4) (by unfold fit;omega) b.cap
      (.inl ⟨b.all,by decide⟩)
    rcases q with rfl|rfl
    · exact t.1
    exact t.2
  by_cases x6:x=6
  · subst x
    exact (reply lo o b.toBase (d:=6) (y:=6) (z:=7) (by unfold fit;omega) b.cap
      (.inl ⟨b.all,by decide⟩)).1
  exact (reply lo o b.toBase (d:=6) (y:=6) (z:=x) (by unfold fit;omega) b.cap
    (.inl ⟨b.all,by decide⟩)).2

theorem BaseRow.playOdd (lo:31≤a) (o:a%2=1) (b:BaseRow a g j P)
    (u:x=a+1 ∨ x=a+3) : Play a 8 (mark a g) true (cut a 8 P x) := by
  have h:=b.stop
  have hg:=b.mode
  have l:=b.start
  rcases u with rfl|rfl
  · exact (reply lo o b.toBase (d:=6) (y:=6) (z:=a+1) (by unfold fit;omega) b.cap
      (.inl ⟨b.all,by decide⟩)).2
  refine (extra lo o b.toBase (y:=6) (z:=a+3) (by omega) (by omega) (.inr ⟨rfl,.inr rfl⟩)
    (b.all 3 (by decide)) (w:=55) ?_ b.cap (.inl (by omega)) ?_).2
  · intro i f
    rw [and_iff_right f,and_iff_right (b.all i f),show (a+i≠a+3)=(i≠3) from propext (by omega)]
    have m:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5:=by omega
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [sixth lo,show tag a (a+3)=14 by have:=bounds lo (a+3);omega]
  exact (b.toBase.extra lo).1

theorem BaseRow.playTwo (lo:31≤a) (o:a%2=1) (b:BaseRow a g j P) :
    Play a 8 (mark a g) true (cut a 8 P (a+2)) := by
  have l:=b.start
  have zero:P a:=b.all 0 (by decide)
  have h:=b.all 2 (by decide)
  by_cases t:j≤a-5
  · have s:=b.toBulk.step lo (by omega) (by omega) (by omega) (by omega)
      h zero (by omega) (.inr (.inr (.inr ⟨t,.inl rfl⟩)))
    exact s.quietPlay lo o (fun u=>u.2 (.inl rfl))
      (.inr (.inr (.inl ⟨(s.low _ (by omega)).mpr ⟨b.all 1 (by decide),by omega⟩,
        fun u=>u.1.2 (.inl rfl),(s.low _ (by omega)).mpr ⟨b.all 3 (by decide),by omega⟩⟩)))
      (fun e=>by omega)
  have s:=b.toBulk.step lo (by omega) (by omega) (by omega) (by omega)
    h (b.all 4 (by decide)) (by omega) (.inr (.inr (.inl ⟨by omega,by omega⟩)))
  refine .pick s.legal (gapLoss lo o ⟨s.next,by omega,?_,?_,?_,?_,?_,?_⟩)
  · exact (s.low _ (by omega)).mpr ⟨zero,by omega⟩
  · exact (s.low _ (by omega)).mpr ⟨b.all 1 (by decide),by omega⟩
  · exact fun u=>u.1.2 (.inl rfl)
  · exact (s.low _ (by omega)).mpr ⟨b.all 3 (by decide),by omega⟩
  · exact fun u=>u.2 (.inl rfl)
  exact (s.low _ (by omega)).mpr ⟨b.all 5 (by decide),by omega⟩

theorem BaseRow.playEdge (lo:31≤a) (o:a%2=1) (b:BaseRow a g j P) (p:P x)
    (i:x=a ∨ a+4≤x) (t:x<a+j)
    (m:x≤a+7 ∨ (∀ t,P t→t<a+j)) :
    Play a 8 (mark a g) true (cut a 8 P x) := by
  have l:=b.start
  have zero:P a:=b.all 0 (by decide)
  obtain ⟨y,s,rel⟩:∃ y,Step a g j x y P ∧ ((x=a ∧ y=a+4) ∨ (a+4≤x ∧ y=a)):=by
    rcases i with e|i
    · subst x; exact ⟨a+4,b.toBulk.step lo (by omega) (by omega) t (by omega)
        p (b.all 4 (by decide)) (by omega) (.inr (.inr (.inl ⟨by omega,by omega⟩))),
        .inl ⟨rfl,rfl⟩⟩
    exact ⟨a,b.toBulk.step lo (by omega) (by omega) t (by omega)
      p zero (by omega) (m.elim (fun d=>.inr (.inl ⟨i,d⟩)) Or.inl),.inr ⟨i,rfl⟩⟩
  have first:= (s.low (a+1) (by omega)).mpr ⟨b.all 1 (by decide),by omega⟩
  refine s.quietPlay lo o ?_ (.inr (.inr (.inr (.inr ⟨first,?_,?_,?_⟩)))) (fun _ _ _=>first)
  · rw [s.low a (by omega)];omega
  · exact (s.low _ (by omega)).mpr ⟨b.all 2 (by decide),by omega⟩
  · exact (s.low _ (by omega)).mpr ⟨b.all 3 (by decide),by omega⟩
  by_cases q:x=a+4 ∨ y=a+4
  · exact .inr ((s.low _ (by omega)).mpr ⟨b.all 5 (by decide),by omega⟩)
  exact .inl ((s.low _ (by omega)).mpr ⟨b.all 4 (by decide),by omega⟩)

end Interval.Eight.Regular
