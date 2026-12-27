import Blind

namespace Fixed
open JournalSix Interval

variable {a c x y i u h s t : Nat} {f : Nat → Nat}

theorem rowS (lt : c<a) (t : Nat) (j : Nat) (v : j≤t*(a-c)) :
    S a c (t*a+j) := by
  induction t generalizing j with
  | zero =>
    rw [Nat.zero_mul] at v
    rw [show j=0 by omega,Nat.zero_mul]; exact .empty
  | succ t ih =>
    rw [Nat.succ_mul] at v
    let b := min j (a-c)
    have g := S.append (ih (j-b) (by unfold b; omega)) (g:=a+b)
      (by omega) (by unfold b; omega)
    rw [Nat.succ_mul]
    rwa [show t*a+a+j=t*a+(j-b)+(a+b) by unfold b; omega]

theorem repr (e : S a c y) : ∃ t j, y=t*a+j ∧ j≤t*(a-c) := by
  induction e with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | @append n g _ lo hi ih =>
    obtain ⟨t,j,rfl,h⟩ := ih
    exact ⟨t+1,j+(g-a),by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul]; omega⟩

theorem rank (lt : c<a) (b : u<a) : S a c (t*a+u) ↔ u≤t*(a-c) := by
  refine ⟨?_,rowS lt _ _⟩
  intro e
  obtain ⟨d,j,v,w⟩ := repr e
  have de : d≤t := by
    apply Classical.byContradiction; intro g
    have h := Nat.mul_le_mul_right a (show t+1≤d by omega)
    rw [Nat.succ_mul] at h
    omega
  have d1 := Nat.mul_le_mul_right (a-c) de
  have d2 := Nat.mul_le_mul_right a de
  omega

theorem band (lt : c<a) (l : i<a) (r : u<a) :
    Hit a c (h*a+i) ((h+s)*a+u) ↔
      (i≤u ∧ u≤i+s*(a-c)) ∨ u+a+(a-c)≤i+s*(a-c) := by
  rw [Nat.add_mul]
  by_cases v : i≤u
  · have b := rank (t:=s) (u:=u-i) lt (by omega)
    constructor
    · rintro ⟨d,w,e⟩
      rw [show d=s*a+(u-i) by omega] at w
      have g := b.mp w
      omega
    · intro t; exact ⟨_,b.mpr (by omega),by omega⟩
  cases s with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    exact iff_of_false (fun q => by have := q.far; omega) (by omega)
  | succ s =>
    rw [Nat.succ_mul,Nat.succ_mul]
    have q := rank (t:=s) (u:=a+u-i) lt (by omega)
    constructor
    · rintro ⟨d,w,e⟩
      rw [show d=s*a+(a+u-i) by omega] at w
      have g := q.mp w
      omega
    · intro t; exact ⟨_,q.mpr (by omega),by omega⟩

theorem divrow (ha : 0<a) (y : Nat) : ∃ t u, u<a ∧ y=t*a+u :=
  ⟨y/a,y%a,Nat.mod_lt _ ha,by rw [Nat.mul_comm,Nat.div_add_mod]⟩

theorem mulOrder (a h t : Nat) (e : h<t) : h*a+a≤t*a := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right a (show h+1≤t by omega)

def slab (P : Board) (a t y : Nat) := P y ∧ t*a≤y ∧ y<t*a+a

def Down (a c : Nat) (P : Board) := (∀ x, P x → init a c x) ∧
  ∀ x y, init a c x → P y → Hit a c x y → P x

theorem below (x : Nat) : Down a c (remaining a c (init a c) x) :=
  ⟨fun _ h => h.1,fun _ _ e g v => ⟨e,fun d => g.2 (Hit.trans d v)⟩⟩

theorem lower (lt : c<a) (e : S a c y) (b : (t+1)*a≤y) (ht : 0<t) :
    ∃ x, init a c x ∧ t*a≤x ∧ x<y ∧ Hit a c x y := by
  obtain ⟨r,u,d,rfl⟩ := divrow (a:=a) (by omega) y
  have p : t+1≤r := by
    apply Classical.byContradiction; intro q
    have g := mulOrder a r (t+1) (by omega)
    omega
  cases r with
  | zero => omega
  | succ n =>
    obtain j := (rank lt d).mp e
    rw [Nat.succ_mul] at j
    let v := min u (n*(a-c))
    have w := rowS lt n v (by unfold v; omega)
    have e1 := Nat.mul_le_mul_right a (show t≤n by omega)
    have e2 : a≤t*a := by simpa using Nat.mul_le_mul_right a (show 1≤t by omega)
    rw [Nat.succ_mul]
    exact ⟨_,⟨by omega,w⟩,by omega,by unfold v; omega,
      shift (by unfold v; omega) (by unfold v; omega)⟩

theorem stable {P : Board} (lt : c<a) (down : Down a c P) (q : Fixed a c P f)
    (pos : 0<t) : Fixed a c (slab P a t) f := by
  have get : ∀ t, 0<t → Fixed a c (fun y => P y ∧ t*a≤y) f := by
    intro n u
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        apply q.restrict (fun _ v => v.1)
        rintro y ⟨hy,_⟩
        have d := q.mate _ hy
        have b := down.1 _ d
        have g := small b.2
        have := b.1
        exact ⟨d,by rw [Nat.one_mul]; omega⟩
      | succ n =>
        have v := ih (by omega)
        apply v.restrict (by intro y hy; have t := hy.2; rw [Nat.succ_mul] at t; exact ⟨hy.1,by omega⟩)
        rintro y ⟨hy,w⟩
        refine ⟨q.mate _ hy,?_⟩
        apply Classical.byContradiction
        intro b
        have my := v.mate _ ⟨hy,by rw [Nat.succ_mul] at w; omega⟩
        have d : floor a c (fun z => P z ∧ (n+1)*a≤z) (f y) := by
          refine ⟨my,?_⟩
          rintro z ⟨_,hz⟩ t
          have e := firstHit t
          rw [Nat.succ_mul] at b
          omega
        have j := v.bottom.mate _ d
        rw [q.invol _ hy] at j
        obtain ⟨x,hx,bx,r,hit⟩ := lower lt (down.1 _ hy).2 w (by omega)
        exact (Nat.ne_of_lt r) (j.2 x ⟨down.2 x y hx hy hit,bx⟩ hit)
  have b := get t pos
  have d := (b.minus (get (t+1) (by omega)).toMatching)
  rw [show (fun y => (P y ∧ t*a≤y) ∧ ¬(P y ∧ (t+1)*a≤y))=slab P a t by
    funext y; apply propext; unfold slab; rw [Nat.succ_mul]; exact ⟨fun ⟨⟨p,t⟩,n⟩ => ⟨p,t,Nat.lt_of_not_ge (fun k => n ⟨p,k⟩)⟩,
      fun ⟨p,t,k⟩ => ⟨⟨p,t⟩,fun z => Nat.not_le.mpr k z.2⟩⟩] at d
  exact d

end Fixed
