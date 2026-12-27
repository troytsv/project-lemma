import EdgePassJay
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

def tiny (q : Nat) := q=1 ∨ q=2 ∨ q=7 ∨ twoBit q
instance (q : Nat) : Decidable (tiny q) := by unfold tiny; infer_instance

def ok (q j : Nat) := decide (occurs q j → Five.small 7 (q-2^j) →
  (tiny q → smallBit (q-2^j)) ∧ (q=15 ∨ q=23 ∨ q=31 → j<3 → twoBit (q-2^j)))

theorem okAll : (List.range 64).all (fun q => (List.range 5).all (ok q)) := by decide +kernel

theorem maskMove (s : Size a c) (f : front P=7) (l : a-3≤x) (r : x<a+2)
    (p : P x) (m : Five.small (front (cut a c P x)) (back a (cut a c P x))) :
    (tiny (back a P) → smallBit (back a (cut a c P x))) ∧
    (back a P=15 ∨ back a P=23 ∨ back a P=31 → x<a → twoBit (back a (cut a c P x))) := by
  have := s.offset; have := s.width
  let j := x-(a-3)
  have b : j<5 := by unfold j; omega
  have e : a-3+j=x := by unfold j; omega
  have d := List.all_eq_true.mp (List.all_eq_true.mp okAll _ (List.mem_range.mpr (backBound P a))) _ (List.mem_range.mpr b)
  have eq := eraseOne s j b (P:=P) (e.symm ▸ p)
  rw [e] at eq
  rw [eq,frontEq s (by omega),f] at m
  rw [eq]
  unfold ok at d
  obtain ⟨t,v⟩ := of_decide_eq_true d ((hasQ s j (by omega)).mp (e.symm ▸ p)) m
  exact ⟨t, fun h k => v h (by omega)⟩

structure One (a c : Nat) (P : Board) : Prop where
  shut : Shut a c P
  f : front P=7
  zone : ∀ x, P x → plain a c x ∨ Jay a c x
  j : jCount a c P%2=0
  n : N c P%2=0
  o : O a c P%2=0
  q : tiny (back a P)
  z : Z a c P%2=0

theorem sum (f : front P=7) : bit P 0 + bit P 1 + bit P 2=3 := by
  obtain ⟨h,i,j⟩ := (front7 P).mp f
  rw [bit1 h,bit1 i,bit1 j]

theorem oneMask (s : Size a c) (u : One a c P) (l : a-3≤x) (r : x<a+2) (p : P x) :
    Return a c (One a c) (cut a c P x) := by
  have := s.width; have := s.offset
  by_cases b : Five.small (front (cut a c P x)) (back a (cut a c P x))
  · have m := (maskMove s u.f l r p b).1 u.q
    have ma : a-3+3=a := by omega
    have e : cut a c P x a := by
      have f := hasQ (P:=cut a c P x) s 3 (by decide)
      rw [ma] at f; rw [f]
      rcases m with h|h <;> rw [h] <;> decide
    have q := eraseOne s 3 (by decide) (P:=cut a c P x) (ma.symm ▸ e)
    rw [ma] at q
    refine .inr ⟨_,e,.inl ⟨(u.shut.after s x).after s a,?_,fun _ h => u.zone _ h.1.1,?_,?_,?_,?_,?_⟩⟩
    · rw [frontEq s (by omega),frontEq s (by omega),u.f]
    · rw [jayStay s (by omega) (by unfold Jay; omega),jayStay s (by omega) (by unfold Jay; omega)]
      exact u.j
    · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.n
    · rw [stayO s (by omega),stayO s (by omega)]; exact u.o
    · unfold tiny smallBit at *; omega
    unfold Z; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.z
  exact .inl (.inl b)

theorem oneA (s : Size a c) (u : One a c P) (l : 3≤x) (r : x<c+1) (p : P x) :
    Return a c (One a c) (cut a c P x) := by
  have := s.width; have := s.offset
  have m := nStep s l r p
  have n := u.n
  by_cases z : Z a c (cut a c P x)%2=0
  · left; right; rw [sameFlag s (by omega),sum u.f]; omega
  obtain ⟨w,i,j,h,v⟩ := popMin (show Z a c (cut a c P x)≠0 by omega)
  have k : a+2<w := by
    have t := u.q
    unfold tiny twoBit back at t
    by_cases b : a+2=w
    · subst w; rw [bit1 h.1] at t; omega
    omega
  have d := u.shut.after s x
  have b := d (w-a) w (.inl (by omega)) h (by unfold D; omega)
  have y := nStep s (by omega) (by omega) b
  refine .inr ⟨_,b,.inl ⟨d.after s _,?_,fun _ g => u.zone _ g.1.1,?_,by omega,?_,?_,?_⟩⟩
  · rw [frontEq s (by omega),frontEq s (by omega),u.f]
  · rw [jayClear s (by omega)]
  · unfold O; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.o
  · rw [backEq s (by omega) (by omega),backEq s (by omega) (by omega)]; exact u.q
  have t : Z a c (cut a c (cut a c P x) (w-a))=0 := by
    apply pop0
    intro t l' r' h'
    have b' := h'.2
    unfold D at b'
    exact v _ l' (by omega) h'.1
  rw [t]

theorem one (s : Size a c) (u : One a c P) : Good a c P := by
  have := s.width; have := s.offset
  apply strategy _ _ (show bounded P from ⟨2*a,by intro x p; have t:=u.zone x p; unfold plain Jay at t; omega⟩) u
  intro Q v
  have n := v.n; have f := sum v.f
  constructor
  · rintro (h|⟨_,_⟩)
    · apply h; rw [v.f]; rcases v.q with e|e|e|e|e|e <;> rw [e] <;> decide
    omega
  intro x p
  rcases v.zone x p with z|t
  case inr =>
    obtain ⟨y,g,b,w⟩ := restoreJay s t p v.j
    unfold Jay at t g
    refine .inr ⟨_,b,.inl ⟨(v.shut.after s x).after s y,?_,fun _ h => v.zone _ h.1.1,w,?_,?_,?_,?_⟩⟩
    · rw [frontEq s (by omega),frontEq s (by omega),v.f]
    · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact n
    · rw [stayO s (by omega),stayO s (by omega)]; exact v.o
    · rw [backEq s (by omega) (by omega),backEq s (by omega) (by omega)]; exact v.q
    unfold Z; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact v.z
  unfold plain at z
  by_cases l : x≤2
  · exact lowTip s l p (by omega)
  by_cases r : x<c+1
  · exact oneA s v (by omega) r p
  by_cases k : x<a+4-2*c
  · have m := dPop (a:=a) (c:=c) (l:=c+1) (r:=a+4-2*c) (by omega) (by omega) k p
    have o := v.o; unfold O at o
    obtain ⟨y,⟨i,j⟩,b,w⟩ := jayExit s (v.shut.after s x) (by unfold O; omega)
    have g := dPop (a:=a) (c:=c) (by omega) i j b
    refine .inr ⟨_,b,.inl ⟨(v.shut.after s x).after s _,?_,fun _ h => v.zone _ h.1.1,by rw [w],?_,?_,?_,?_⟩⟩
    · rw [frontEq s (by omega),frontEq s (by omega),v.f]
    · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact n
    · unfold O; omega
    · rw [backEq s (by omega) (by omega),backEq s (by omega) (by omega)]; exact v.q
    unfold Z; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact v.z
  by_cases j : x<a+2
  · exact oneMask s v (by omega) j p
  have o := v.z; unfold Z at o
  have m := dPop (a:=a) (c:=c) (l:=a+2) (r:=a+c+1) (by omega) (by omega) (by omega) p
  obtain ⟨y,i,j',b⟩ := popPoint (show pop (cut a c Q x) (a+2) (a+c+1)≠0 by omega)
  have g := dPop (a:=a) (c:=c) (by omega) i j' b
  have q := v.q
  have t : ¬Q (a+2) := by
    intro h; unfold tiny twoBit back at q; rw [bit1 h] at q; omega
  have xx : a+2<x := by
    have : x≠a+2 := by rintro rfl; contradiction
    omega
  have yy : a+2<y := by
    have : y≠a+2 := by rintro rfl; exact t b.1
    omega
  refine .inr ⟨_,b,.inl ⟨(v.shut.after s x).after s _,?_,fun _ h => v.zone _ h.1.1,?_,?_,?_,?_,?_⟩⟩
  · rw [frontEq s (by omega),frontEq s (by omega),v.f]
  · rw [jayStay s (by omega) (by unfold Jay; omega),jayStay s (by omega) (by unfold Jay; omega)]
    exact v.j
  · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact n
  · rw [stayO s (by omega),stayO s (by omega)]; exact v.o
  · rw [backEq s (by omega) (by omega),backEq s (by omega) (by omega)]; exact q
  unfold Z; omega

#print axioms one
end
end EdgePass
