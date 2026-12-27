import CoastPassBasis
import CoastPassRows
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {g : Nat → Joint}

theorem drain {p : Tip} {v b : Joint} {s : Nat}
    (hold : stride v v (stride v v s) = stride v v s)
    (now : doneAt v v b p s=1) (later : doneAt v v b p (stride v v s)=1)
    (one : g 1=b) (rest : ∀ i, 2≤i → i≤3+2*m → g i=v) :
    inside g p m s=1 := by
  cases m with
  | zero => rw [inside,rest 3 (by omega) (by omega),rest 2 (by omega) (by omega),one,now]
  | succ m =>
    rw [inside,rest (3+2*m+2) (by omega) (by omega),rest (3+2*m+1) (by omega) (by omega)]
    exact constant hold later one (fun j u v=>rest j u (by omega))

structure Cut (u v w b : Joint) (p : Tip) (o s : Nat) : Prop where
  beginAt : openAt u u u 6=s
  stay : stride u u s=s
  third : o=1 → doneAt w v b p s=1
  finish : ∀ t, t=(if o=1 then openAt u w v 6 else openAt u u w 6) ∨
      t=(if o=1 then stride w v s else stride u w s) →
      stride v v (stride v v t)=stride v v t ∧ doneAt v v b p t=1 ∧
      doneAt v v b p (stride v v t)=1

theorem cutWord {p : Tip} {u v w b : Joint} {o s : Nat}
    (c₀ : Cut u v w b p o s) (l : 3≤t) (h : t<3+2*m+3) (d : t%2=o)
    (one : g 1=b) (low : ∀ i, 2≤i → i<t → g i=v) (atT : g t=w)
    (high : ∀ i, t<i → i≤3+2*m+3 → g i=u) :
    inside g p m (header m g 6)=1 := by
  have endAt {j z} (e : 3+2*j<t)
      (r : z=(if o=1 then openAt u w v 6 else openAt u u w 6) ∨
       z=(if o=1 then stride w v s else stride u w s)) : inside g p j z=1 := by
    obtain ⟨x,y,b'⟩:=c₀.finish _ r
    exact drain x y b' one (fun i b r=>low i b (by omega))
  rw [header,high _ h (by omega)]
  by_cases e : 3+2*m+2=t
  · rw [e,atT,low _ (by omega) (by omega)]
    exact endAt (by omega) (.inl (by rw [ite_eq_left (by omega : o=1)]))
  rw [high _ (by omega) (by omega)]
  by_cases z : 3+2*m+1=t
  · rw [z,atT]
    exact endAt (by omega) (.inl (by rw [ite_eq_right (by omega : o≠1)]))
  rw [high _ (by omega) (by omega),c₀.beginAt]
  suffices ∀ j, t≤3+2*j → 3+2*j≤3+2*m → inside g p j s=1 from this _ (by omega) (by omega)
  intro j
  induction j with
  | zero =>
    intro h _
    rw [inside,show 3=t by omega,atT,low 2 (by omega) (by omega),one,c₀.third (by omega)]
  | succ j ih =>
    intro q r
    rw [inside]
    by_cases p : 3+2*j+2=t
    · rw [p,atT,low _ (by omega) (by omega)]
      exact endAt (by omega) (.inr (by rw [ite_eq_left (by omega : o=1)]))
    rw [high _ (by omega) (by omega)]
    by_cases w : 3+2*j+1=t
    · rw [w,atT]
      exact endAt (by omega) (.inr (by rw [ite_eq_right (by omega : o≠1)]))
    rw [high _ (by omega) (by omega),c₀.stay]
    exact ih (by omega) (by omega)

def allTip : Tip := ⟨true,true,true⟩
theorem choice0 : Cut behindH pair dropD pair neither 0 190 := by
  constructor
  · decide +kernel
  · decide +kernel
  · omega
  rintro t (rfl|rfl) <;> decide +kernel

theorem choice1 : Cut behindH pair dropD dropD allTip 1 190 := by
  constructor
  · decide +kernel
  · decide +kernel
  · intro _;decide +kernel
  rintro t (rfl|rfl) <;> decide +kernel

theorem choice2 : Cut pair behindH lastN behindH neither 1 156 := by
  constructor
  · decide +kernel
  · decide +kernel
  · intro _;decide +kernel
  rintro t (rfl|rfl) <;> decide +kernel

theorem choice3 : Cut pair behindH lastN dropD right 0 156 := by
  constructor
  · decide +kernel
  · decide +kernel
  · omega
  rintro t (rfl|rfl) <;> decide +kernel

theorem lastWord (m : Nat) (h : g (3+2*m+3)=lastN)
    (l : g 1=first) (v : g 2=pair) (w : g 3=dropD)
    (r : ∀ i, 4≤i → i<3+2*m+3 → g i=behindH) :
    inside g right m (header m g 6)=1 := by
  rw [header,h,r _ (by omega) (by omega),r _ (by omega) (by omega)]
  suffices ∀ j s, j≤m → (s=134 ∨ s=538) → inside g right j s=1 from
    this m _ (by omega) (by decide +kernel)
  intro j
  induction j with
  | zero =>
    intro s _ e
    rw [inside,w,v,l]
    rcases e with rfl|rfl <;> decide +kernel
  | succ j ih =>
    intro s z e
    rw [inside,r _ (by omega) (by omega),r _ (by omega) (by omega)]
    apply ih _ (by omega)
    rcases e with rfl|rfl <;> decide +kernel

#print axioms cutWord
#print axioms lastWord
end
end Screen.Coast.GapPass
