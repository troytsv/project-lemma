import Mass

namespace Fixed
open JournalSix Interval

variable {a c x i t q d h : Nat} {f : Nat → Nat}

theorem countFirst (lt : c<a) (hc : 0<c) (e : init a c x)
    (p : Fixed a c (left a c x) f) :
    (x<2*a → (a-c)%2=0) ∧ (2*a≤x → (a-c)%2=1) := by
  have v := stable lt (below x) p (t:=1) (by omega)
  have z := small e.2
  have xp := e.1
  have eq : slab (left a c x) a 1 = (fun y => seg a (2*a-c+1) y ∧ y≠x) := by
    funext y; apply propext
    rw [slab,Nat.one_mul]
    constructor
    · rintro ⟨⟨⟨_,u⟩,w⟩,b,g⟩
      have s := small u
      exact ⟨⟨b,by omega⟩,fun m => w (m.symm ▸ self _ _ _)⟩
    · rintro ⟨⟨l,g⟩,t⟩
      exact ⟨⟨⟨by omega,gen l (by omega)⟩,by
        intro hit; have r := firstHit (show Hit a c x y from hit); omega⟩,l,by omega⟩
  rw [eq] at v
  have n := v.toMatching.parity (l:=a) (r:=2*a-c+1) (fun _ w => w.1)
  constructor
  · intro smallx
    have m := popDrop (P:=fun _ => True) (Q:=fun y => seg a (2*a-c+1) y ∧ y≠x)
      (l:=a) (r:=2*a-c+1) (x:=x) (by omega) (by omega) trivial (by
        intro j u g; simp [seg,u,g])
    rw [popfull (fun _ _ _ => trivial)] at m
    omega
  · intro big
    rw [popfull (fun y s t => ⟨⟨s,t⟩,by omega⟩)] at n
    omega

theorem lastBlock (lt : c<a) (hc : 0<c) :
    ∃ q d : Nat, 0<q ∧ 1≤d ∧ d≤a-c ∧ q*(a-c)+d=a := by
  let q := (a-1)/(a-c)
  let d := (a-1)%(a-c)+1
  have p : 1≤q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simp; omega)
  have g : (a-1)%(a-c)<a-c := Nat.mod_lt _ (by omega)
  refine ⟨q,d,p,by unfold d; omega,by unfold d; omega,?_⟩
  unfold q d
  rw [Nat.mul_comm,← Nat.add_assoc,Nat.div_add_mod]
  omega

/- A saturated row loses the middle interval beginning at i,
   as long as the preceding deletion interval has not wrapped. -/
theorem evenGap (lt : c<a) {s : Nat} (h0 : 0<h)
    (full : a≤(h+s)*(a-c)+1) (i0 : i<a) (clear : i+s*(a-c)<a+(a-c))
    (p : Fixed a c (left a c (h*a+i)) f) :
    (max i (a-s*(a-c)-1))%2=0 := by
  let L := (h+s)*a
  let B := L+min a (i+s*(a-c)+1)
  let A := L+i
  let C := slab (left a c (h*a+i)) a (h+s)
  have gt : 0<L := Nat.mul_pos (by omega) (by omega)
  have t := (stable lt (below _) p (t:=h+s) (by omega)).toMatching.parity
    (l:=L) (r:=L+a) (fun _ e => e.2)
  have w : ∀ y, C y ↔ L≤y ∧ y<L+a ∧ ¬(A≤y ∧ y<B) := by
    intro y
    have block : L≤y → y<L+a →
        (C y ↔ ¬(A≤y ∧ y<B)) := by
      intro l r
      have g := band (h:=h) (s:=s) (u:=y-L) lt i0 (by omega)
      have e := rank (t:=h+s) (u:=y-L) lt (by omega)
      rw [show (h+s)*a+(y-L)=y by exact Nat.add_sub_cancel' l] at g e
      change ((0<y ∧ S a c y) ∧ ¬Hit a c (h*a+i) y) ∧ L≤y ∧ y<L+a ↔ _
      rw [e,g]
      unfold A B; omega
    exact ⟨fun v => ⟨v.2.1,v.2.2,(block v.2.1 v.2.2).mp v⟩,
      fun v => (block v.1 v.2.1).mpr v.2.2⟩
  have parts : ∀ r, L≤r → r≤L+a →
      pop C L r + (min B r - min A r) = r-L := by
    intro r l b
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases e : L≤r
      · have j := ih e (by omega)
        rw [pop,ite_eq_left e]
        rcases digit C r with ⟨dig,g⟩|⟨dig,g⟩ <;> rw [dig] <;> rw [w] at g <;>
          unfold A B at * <;> omega
      · rw [pop0 (by intro _ l r; omega)]
        unfold A B; omega
  have y := parts (L+a) (by omega) (by omega)
  change pop C L (L+a)%2=0 at t
  unfold A B at y; omega

theorem secondParity (lt : c<a) (hc : 0<c)
    (kodd : (a-c)%2=1) (i0 : i<a) (io : i%2=1) (g : S a c (2*a+i))
    (p : Fixed a c (left a c (2*a+i)) f) : False := by
  obtain ⟨q,d,b,d0,l,eq⟩ := lastBlock lt hc
  have v := (rank (t:=2) lt i0).mp g
  cases q with
  | zero => omega
  | succ q =>
    rw [Nat.succ_mul] at eq
    have h1 := evenGap lt (h:=2) (s:=q) (by omega)
      (by rw [Nat.add_mul]; omega) i0 (by omega) p
    have h2 := evenGap lt (h:=2) (s:=q+1) (by omega)
      (by rw [Nat.add_mul,Nat.succ_mul q (a-c)]; omega) i0 (by rw [Nat.succ_mul]; omega) p
    rw [Nat.succ_mul] at h2
    omega

end Fixed
namespace Fixed
open JournalSix Interval
variable {a c x h i : Nat} {f : Nat → Nat}

theorem lateParity (lt : c<a) (big : 3≤h) (i0 : i<a)
    (p : Fixed a c (left a c (h*a+i)) f) : False := by
  have lo := mulOrder a 2 h (by omega)
  have b := cutParity lt p (t:=2) (l:=min a (2*(a-c)+1)) (by omega)
    (by
      intro z u
      rw [rank lt u]
      exact ⟨fun e => by omega,fun e => ⟨by omega,fun t => by have := t.far; omega⟩⟩)
    (by omega)
  have d := Nat.mul_le_mul_right (a-c) (show 2≤h by omega)
  have m := evenGap lt (h:=h) (s:=0) (by omega)
    (by simp; omega) i0 (by simp; omega) p
  simp only [Nat.zero_mul,Nat.sub_zero] at m
  omega

theorem necessary (hc : 0<c) (lt : c<a) (e : init a c x)
    (p : Fixed a c (left a c x) f) :
    a%2=1 ∧ c%2=1 ∧ a≤x ∧ x+c≤2*a ∧ x%2=1 := by
  have io := odd lt e p
  obtain ⟨g,k⟩ := countFirst lt hc e p
  have s := small e.2
  have xp := e.1
  obtain ⟨n,j,b,rfl⟩ := divrow (a:=a) (by omega) x
  match n with
  | 0 => rw [Nat.zero_mul] at xp s; omega
  | 1 =>
    have par := g (by rw [Nat.one_mul]; omega)
    by_cases o : a%2=1
    · rw [Nat.one_mul] at io s xp ⊢; omega
    obtain ⟨q,d,_,g,v,w⟩ := lastBlock lt hc
    have y := Nat.mul_mod q (a-c) 2
    rw [par,Nat.mul_zero] at y
    have t := evenGap lt (h:=1) (s:=q) (by omega) (by rw [Nat.add_mul,Nat.one_mul]; omega)
      b (by rw [Nat.one_mul] at s; omega) p
    rw [Nat.one_mul] at io
    omega
  | 2 => exact False.elim (secondParity lt hc (k (by omega)) b (by omega) e.2 p)
  | h+3 => exact False.elim (lateParity lt (by omega) b p)
end Fixed
