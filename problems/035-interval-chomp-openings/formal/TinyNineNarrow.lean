import TinyNineLocal
open Interval.Rotor (Form Fits Matrix span norm stage digit step dfa cap clipped Cropped stage_right stage_next stage_lt norm_end stage_end stage_zero stage_wrap norm_zero stage_tail)

namespace Interval.Crank
variable {F : Form}

abbrev Table := Nat → Nat → Nat → Nat
abbrev MainRel := Nat → Nat → Nat → (Nat → Nat) → Prop
abbrev SubRel := Nat → Nat → Nat → Nat → Nat → Prop

/-- Read physical columns 0 through a-1. Input is absolute, table letters are relative. -/
def eval (A : Table) (k : Nat) (H : Nat → Nat) (a s : Nat) : Nat :=
  match a with
  | 0 => s
  | n+1 => A n (eval A k H n s) (H n - k)

def nextF (T : Table) (k q i h : Nat) (f : Nat → Nat) : Nat → Nat :=
  fun l => if l = 0 then T i (f 0) (min (k+h) (q+2) - min k q)
         else T i (f (l-1)) (min (k+h) (q+3) - min k q)

def postLetter (a k q i h w : Nat) : Nat :=
  min (k+h) (q+1 + if a ≤ i+w then 1 else 0) - min k q

structure Laws (F : Form) (a k q : Nat) (A T : Table) (main : MainRel) (sub : SubRel) : Prop where
  dead : ∀ i h, i < a → h < 4 → A i 0 h = 0
  mainStep : ∀ i d p f, i < a → main i d p f → ∀ h, h < 4 →
    ∃ e, (if q < k+h ∧ live a q i then
            sub (i+1) (A i d h) (T i (f (F.c-1)) (q - min k q)) (F.c-1-i) e
          else e = A i d h) ∧
      ((e = 0 ∧ A i p h = 0) ∨ main (i+1) e (A i p h) (nextF T k q i h f))
  mainEnd : ∀ d p f, main a d p f → (p = 1 ↔ d = 1)
  subStep : ∀ i d s w e, i < a → w ≤ (F.c-1) → sub i d s w e → ∀ h, h < 4 →
    sub (i+1) (A i d h) (T i s (postLetter a k q i h w)) w (A i e h)
  subEnd : ∀ d s w e, w ≤ (F.c-1) → sub a d s w e → (e = 1 ↔ d = 1 ∧ s ≠ 1)

end Interval.Crank

namespace Interval.Crank
variable {F : Form}

theorem eval_congr (A : Table) (k : Nat) {H G : Nat → Nat} (a s : Nat)
    (same : ∀ j, j < a → H j = G j) : eval A k H a s = eval A k G a s := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [eval,eval,same a (by omega),ih (fun j hj => same j (by omega))]

namespace Narrow

/-- Read the next n columns, starting at i. -/
private def step (A : Table) (k : Nat) (H : Nat → Nat) (n i s : Nat) : Nat :=
  match n with
  | 0 => s
  | m+1 => step A k H m (i+1) (A i s (H i-k))

private theorem join_steps (A : Table) (k : Nat) (H : Nat → Nat) (n i s : Nat) :
    step A k H n i (eval A k H i s) = eval A k H (i+n) s := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [step, show i+(n+1) = i+1+n by omega]
    exact ih (i+1)

private def finish (A : Table) (k : Nat) (H : Nat → Nat) (a i s : Nat) :=
  step A k H (a-i) i s

private theorem finish_eval (A : Table) (k : Nat) (H : Nat → Nat) (a i s : Nat) (hi : i ≤ a) :
    finish A k H a i (eval A k H i s) = eval A k H a s := by
  unfold finish
  rw [join_steps,Nat.add_sub_of_le hi]

private theorem finish_end (A : Table) (k : Nat) (H : Nat → Nat) (a s : Nat) :
    finish A k H a a s = s := by
  unfold finish
  rw [Nat.sub_self,step]

private theorem finish_step (A : Table) (k : Nat) (H : Nat → Nat) (a i s : Nat) (hi : i < a) :
    finish A k H a i s = finish A k H a (i+1) (A i s (H i-k)) := by
  unfold finish
  rw [show a-i = a-(i+1)+1 by omega, step]

private theorem dead {a k : Nat} {H : Nat → Nat} {A : Table}
    (hz : ∀ i h, i < a → h < 4 → A i 0 h = 0) (ok : Good F a k H)
    (n i : Nat) (len : i+n=a) : finish A k H a i 0 = 0 := by
  induction n generalizing i with
  | zero =>
    rw [show i=a by omega,finish_end]
  | succ n ih =>
    have hi : i < a := by omega
    have := ok.2.2.1 i hi
    rw [finish_step A _ _ _ _ _ hi,hz i _ hi (by omega)]
    exact ih (i+1) (by omega)

/-- f l has read the prefix with cap q+2, except for its final l columns. -/
private def pre (q i l : Nat) (H : Nat → Nat) (j : Nat) : Nat :=
  min (H j) (q+2 + if i ≤ j+l then 1 else 0)

private def prefixOK (F : Form) (T : Table) (k q i : Nat) (H f : Nat → Nat) : Prop :=
  ∀ l, l ≤ (F.c-1) → f l = eval T (min k q) (pre q i l H) i 1

private theorem prefix_step {T : Table} {k q i : Nat} {H f : Nat → Nat}
    (ok : prefixOK F T k q i H f) (h : Nat) (eq : k+h = H i) :
    prefixOK F T k q (i+1) H (nextF T k q i h f) := by
  intro l hl
  have prev : eval T (min k q) (pre q (i+1) l H) i 1 = f (l-1) := by
    rw [ok (l-1) (by omega)]
    apply eval_congr
    intro j hj
    unfold pre
    (repeat' split) <;> omega
  unfold nextF
  rw [eval,prev,eq]
  by_cases e : l = 0
  · subst l
    have last : pre q (i+1) 0 H i = min (H i) (q+2) := by
      unfold pre
      split <;> omega
    rw [last,ite_eq_left rfl]
  · have last : pre q (i+1) l H i = min (H i) (q+3) := by
      unfold pre
      split <;> omega
    rw [last,ite_eq_right e]

private theorem prefix_attack {a i k q : Nat} {T : Table} {H f : Nat → Nat}
    (ok : prefixOK F T k q i H f) (legal : q < H i) :
    eval T (min k q) (clipped F a q i H) (i+1) 1 = T i (f (F.c-1)) (q-min k q) := by
  have prev : eval T (min k q) (clipped F a q i H) i 1 = f (F.c-1) := by
    rw [ok (F.c-1) (by omega)]
    apply eval_congr
    intro j hj
    unfold clipped pre cap
    rw [ite_eq_right (show j ≠ i by omega),ite_eq_left hj]
    (repeat' split) <;> omega
  have current : clipped F a q i H i = q := by
    simp [clipped,cap,Nat.min_eq_right (Nat.le_of_lt legal)]
  rw [eval,prev,current]

private theorem suffix_attack {a i q : Nat} {H : Nat → Nat} :
    ∀ j, i+1 ≤ j → j < a →
      clipped F a q i H j = min (H j) (q+1 + if a ≤ j+(F.c-1-i) then 1 else 0) := by
  intro j after hj
  unfold clipped cap
  rw [ite_eq_right (show j ≠ i by omega),ite_eq_right (show ¬j < i by omega)]
  (repeat' split) <;> omega

end Narrow
end Interval.Crank

namespace Interval.Crank.Narrow
variable {F : Form}

variable {a k q : Nat} {A T : Table} {main : MainRel} {sub : SubRel} {H : Nat → Nat}

private theorem subtract (laws : Laws F a k q A T main sub) (ok : Good F a k H)
    (n i : Nat) (len : i+n=a) (w : Nat) (hw : w ≤ (F.c-1)) (G : Nat → Nat)
    (post : ∀ j, i ≤ j → j < a → G j = min (H j) (q+1 + if a ≤ j+w then 1 else 0))
    {d s e : Nat} (rel : sub i d s w e) :
    finish A k H a i e = 1 ↔ finish A k H a i d = 1 ∧ finish T (min k q) G a i s ≠ 1 := by
  induction n generalizing i d s e with
  | zero =>
    have : i=a := by omega
    subst i
    rw [finish_end,finish_end,finish_end]
    exact laws.subEnd _ _ _ _ hw rel
  | succ n ih =>
    have hi : i < a := by omega
    have := ok.2.2.1 i hi
    have hh : H i - k < 4 := by omega
    have next := laws.subStep _ _ _ _ _ hi hw rel (H i-k) hh
    rw [postLetter,show k+(H i-k)=H i by omega,←post i (by omega) hi] at next
    rw [finish_step A _ _ _ _ _ hi,finish_step A _ _ _ _ _ hi,
        finish_step T _ _ _ _ _ hi]
    exact ih (i+1) (by omega) (fun j hj => post j (by omega)) next

private def attack (F : Form) (a k q : Nat) (T : Table) (H : Nat → Nat) (i : Nat) : Prop :=
  i < a ∧ live a q i ∧ q < H i ∧ eval T (min k q) (clipped F a q i H) a 1 = 1

private theorem one_column (laws : Laws F a k q A T main sub) (ok : Good F a k H)
    {i d p : Nat} {f : Nat → Nat} (hi : i < a) (pref : prefixOK F T k q i H f)
    (rel : main i d p f) :
    ∃ e, (finish A k H a (i+1) e = 1 ↔ finish A k H a i d = 1 ∧ ¬attack F a k q T H i) ∧
      ((e = 0 ∧ A i p (H i-k) = 0) ∨
       main (i+1) e (A i p (H i-k)) (nextF T k q i (H i-k) f)) := by
  have := ok.2.2.1 i hi
  obtain ⟨e,subtr,next⟩ := laws.mainStep _ _ _ _ hi rel (H i-k) (by omega)
  rw [show k+(H i-k)=H i by omega] at subtr
  refine ⟨e,?_,next⟩
  rw [finish_step A _ _ _ _ _ hi]
  split at subtr
  · rename_i legal
    have hit := subtract laws ok (a-(i+1)) (i+1) (by omega) (F.c-1-i) (by omega)
      (clipped F a q i H) suffix_attack subtr
    rw [←prefix_attack (a:=a) pref legal.1,finish_eval _ _ _ _ _ _ (by omega)] at hit
    unfold attack
    rw [and_iff_right hi,and_iff_right legal.2,and_iff_right legal.1]
    exact hit
  · rename_i illegal
    have no : ¬attack F a k q T H i := fun h => illegal ⟨h.2.2.1,h.2.1⟩
    rw [subtr]
    exact ⟨fun h => ⟨h,no⟩, And.left⟩

private theorem remainder (laws : Laws F a k q A T main sub) (ok : Good F a k H)
    (n i : Nat) (len : i+n=a) {d p : Nat} {f : Nat → Nat} (pref : prefixOK F T k q i H f)
    (rel : (d=0 ∧ p=0) ∨ main i d p f) :
    finish A k H a i p = 1 ↔ finish A k H a i d = 1 ∧
        ¬∃ j, i ≤ j ∧ attack F a k q T H j := by
  induction n generalizing i d p f with
  | zero =>
    have : i=a := by omega
    subst i
    have no : ¬∃ j, a ≤ j ∧ attack F a k q T H j := by
      rintro ⟨j,hj,h⟩
      exact Nat.not_lt_of_ge hj h.1
    rw [finish_end,finish_end]
    rcases rel with ⟨rfl,rfl⟩ | h
    · simp
    · exact ⟨fun e => ⟨(laws.mainEnd _ _ _ h).mp e,no⟩,
              fun e => (laws.mainEnd _ _ _ h).mpr e.1⟩
  | succ n ih =>
    rcases rel with ⟨rfl,rfl⟩ | h
    · rw [dead laws.dead ok _ _ len]
      simp
    have hi : i < a := by omega
    have := ok.2.2.1 i hi
    obtain ⟨e,atI,next⟩ := one_column laws ok hi pref h
    have suffix := ih (i+1) (by omega) (prefix_step pref (H i-k) (by omega)) next
    rw [finish_step A _ _ _ _ _ hi,suffix,atI]
    constructor
    · rintro ⟨⟨hd,now⟩,later⟩
      refine ⟨hd,?_⟩
      rintro ⟨j,hj,hit⟩
      by_cases eq : i = j
      · exact now (eq ▸ hit)
      · exact later ⟨j,by omega,hit⟩
    · rintro ⟨hd,no⟩
      refine ⟨⟨hd,fun hit => no ⟨i,by omega,hit⟩⟩,?_⟩
      rintro ⟨j,hj,hit⟩
      exact no ⟨j,by omega,hit⟩

end Interval.Crank.Narrow

namespace Interval.Crank
variable {F : Form}
open Narrow

/-- Remove exactly the words with an accepting child in row q. The local laws
    suffice for all q. The physical application will use rows 1 through k+2. -/
theorem narrow {a k q : Nat} {A T : Table} {main : MainRel} {sub : SubRel}
    {H : Nat → Nat} {d p : Nat} (laws : Laws F a k q A T main sub)
    (_ha : Fits F a) (ok : Good F a k H) (_hq : 1 ≤ q) (_hu : q ≤ k+2)
    (init : main 0 d p (fun _ => 1)) :
    eval A k H a p = 1 ↔ eval A k H a d = 1 ∧
      ¬∃ i, i < a ∧ live a q i ∧ q < H i ∧
            eval T (min k q) (clipped F a q i H) a 1 = 1 := by
  have zero (s : Nat) : finish A k H a 0 s = eval A k H a s :=
    finish_eval A k H a 0 s (by omega)
  have b := remainder laws ok a 0 (by omega) (d:=d) (p:=p) (f:=fun _ => 1)
    (fun _ _ => rfl) (Or.inr init)
  simpa only [zero,Nat.zero_le,true_and,attack] using b

#print axioms eval_congr
#print axioms narrow
end Interval.Crank

