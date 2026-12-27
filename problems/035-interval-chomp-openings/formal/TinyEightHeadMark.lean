import TinyEightSpatial
import TinyEightBurn
import EightHeadSpec

namespace Interval.Eight.Cube.Head

variable {a m x n j z b : Nat} {P : Board}

theorem invert (v : View a P m) (t : Nat) : (inv t).testBit m ↔ ¬t.testBit m := by
  rw [inv,Nat.testBit_xor,sky_ok v.small]
  cases t.testBit m <;> decide

theorem Tread (v : View a P m) (l:j<6) : (T j).testBit m ↔ P j := by
  rw [T,plane_ok _ _ _ (by omega)]
  simpa only [v.small,decide_true,Bool.true_and] using
    (v.sees (i:=j) (by omega) (show cell a j=j by simp [cell,l]))

theorem Hread (lo:31≤a) (v : View a P m) (l:j<7) :
    (H j).testBit m ↔ P (a-7+j) := by
  rw [H,plane_ok _ _ _ (by omega)]
  simpa only [v.small,decide_true,Bool.true_and] using
    (v.sees (i:=6+j) (by omega) (show cell a (6+j)=a-7+j by unfold cell; split <;> omega))

theorem Uread (lo:31≤a) (v : View a P m) (l:j<6) :
    (U j).testBit m ↔ P (a+j) := by
  rw [U,plane_ok _ _ _ (by omega)]
  simpa only [v.small,decide_true,Bool.true_and] using
    (v.sees (i:=13+j) (by omega) (show cell a (13+j)=a+j by unfold cell; split <;> omega))

theorem initial (v:View a P m) (l:x<7) :
    (left x).testBit m ↔ ∃ b, b<x ∧ (P b ∧ ∀ j, j<b → ¬P j) ∧ b%2=1 := by
  rw [left,some_eq]
  apply exists_congr
  intro b
  apply and_congr_right
  intro t
  by_cases h:b%2=1
  · rw [ite_eq_left h,Nat.testBit_and,Bool.and_eq_true,Tread v (by omega),
      invert v,some_eq,and_iff_left h]
    apply and_congr_right;intro _
    exact ⟨fun g i e p=>g ⟨i,e,(Tread v (by omega)).mpr p⟩,
      fun g ⟨i,e,p⟩=>g i e ((Tread v (by omega)).mp p)⟩
  simp [h]

theorem lastOnly (lo:31≤a) (v:View a P m) (l:x<7) :
    (right x).testBit m ↔ pop P (a-7+x) a=1 ∧ P (a-1) := by
  rw [right,Nat.testBit_and,Bool.and_eq_true,Hread lo v (by omega),invert v,some_eq,
    show a-7+6=a-1 by omega]
  constructor
  · rintro ⟨p,g⟩
    refine ⟨popSingle (by omega) (by omega) p ?_,p⟩
    intro i t u s
    apply Classical.byContradiction;intro q
    apply g
    refine ⟨i-(a-7+x),by omega,(Hread lo v (by omega)).mpr ?_⟩
    rwa [show a-7+(x+(i-(a-7+x)))=i by omega]
  rintro ⟨k,p⟩
  refine ⟨p,?_⟩
  rintro ⟨j,t,r⟩
  have y:=(Hread lo v (by omega)).mp r
  have d:=popDrop (Q:=fun z=>P z ∧ z≠a-1) (show a-7+x≤a-1 by omega)
    (show a-1<a by omega) p (fun _ _ _=>Iff.rfl)
  have w:=popDrop (Q:=fun z=>(P z ∧ z≠a-1) ∧ z≠a-7+(x+j))
    (show a-7+x≤a-7+(x+j) by omega) (show a-7+(x+j)<a by omega)
    (show (fun z=>P z ∧ z≠a-1) (a-7+(x+j)) from ⟨y,by omega⟩) (fun _ _ _=>Iff.rfl)
  omega

theorem hit_ok (lo:31≤a) (v:View a P m) (l:x<7) :
    (hit x).testBit m ↔ Interval.Eight.Head.Low a P x := by
  have t:∀ j,j<x → ((T j).testBit m ↔ P (0+j)) :=
    fun j h=>by rw [Nat.zero_add,Tread v (by omega)]
  have u:∀ j,j<x → ((U j).testBit m ↔ P (a+j)) :=fun j h=>Uread lo v (by omega)
  have w:∀ j,j<7-x → ((H (x+j)).testBit m ↔ P (a-7+x+j)) :=
    fun j h=>by rw [Nat.add_assoc,Hread lo v (by omega)]
  simp only [hit,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
    flip_eq t,flip_eq w,flip_eq u,invert v,no_eq u,initial v l,lastOnly lo v l,
    Uread lo v (j:=0) (by decide),Interval.Eight.Head.Low,Nat.zero_add,Nat.add_zero,
    show a-7+x+(7-x)=a by omega,and_assoc]

theorem single_ok {r:Nat→Nat} {R:Board} (v:View a P m)
    (h:∀ j,j<n → ((r j).testBit m ↔ R j)) (l:b<n) :
    (single r n b).testBit m ↔ ∀ j,j<n→(R j ↔ j=b) := by
  rw [single,Nat.testBit_and,Bool.and_eq_true,h b l,invert v,some_eq]
  constructor
  · rintro ⟨p,q⟩ j u
    by_cases e:j=b
    · subst j;simp [p]
    have n : ¬R j := fun w=>q ⟨j,u,by rw [ite_eq_right e,h j u];exact w⟩
    simp [n,e]
  intro w
  refine ⟨(w b l).mpr rfl,?_⟩
  rintro ⟨i,r,p⟩
  by_cases t:i=b
  · simp [t] at p
  rw [ite_eq_right t,h i r,w i r] at p
  exact t p

theorem high_ok (lo:31≤a) (v:View a P m) :
    west a P=0 ∧ east a P%2=0 ∧ high.testBit m ↔
    ∃ b,b<6 ∧ b%2=1 ∧ Interval.Eight.Head.High a P b := by
  have hh : ∀ b,b<6→
      ((if b%2=1 then single T 6 b &&& single H 7 b else 0).testBit m ↔
        b%2=1 ∧ (∀ j,j<6 → (P j ↔ j=b)) ∧ (∀ j,j<7 → (P (a-7+j) ↔ j=b))) := by
    intro b l
    by_cases d:b%2=1
    · rw [ite_eq_left d,Nat.testBit_and,Bool.and_eq_true,
        single_ok (R:=P) v (fun j t=>Tread v t) l,
        single_ok (R:=fun j=>P (a-7+j)) v (fun j t=>Hread lo v t) (by omega),
        and_iff_right d]
    simp [d]
  rw [high,some_eq]
  constructor
  · rintro ⟨west0,e,⟨b,l,t⟩⟩
    obtain ⟨d,f,g⟩:=(hh b l).mp t
    refine ⟨b,l,d,?_,g,e⟩
    intro j r
    by_cases q:j<6
    · exact f j q
    apply iff_of_false _ (by omega)
    intro p
    have t:=popDrop (Q:=fun x=>P x ∧ x≠j) (show 6≤j by omega) r p (fun _ _ _=>Iff.rfl)
    unfold west at west0
    omega
  rintro ⟨b,l,d,f,g,e⟩
  exact ⟨pop0 (fun i q r t=>by have := (f i r).mp t;omega),e,b,l,
    (hh b l).mpr ⟨d,fun i q=>f i (by omega),g⟩⟩

theorem mark_ok (lo:31≤a) (v:View a P m) :
    ((west a P=0 ∧ east a P%2=0 ∧ high.testBit m) ∨ low.testBit m) ↔
    Interval.Eight.Head.trigger a P := by
  rw [high_ok lo v,or_comm,low,some_eq,Interval.Eight.Head.trigger]
  exact or_congr (exists_congr fun _=>and_congr_right fun t=>hit_ok lo v t) Iff.rfl

end Interval.Eight.Cube.Head
