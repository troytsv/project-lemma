import Fixed

namespace Fixed
open JournalSix Interval

variable {P : Board} {a c x y d h u : Nat} {f : Nat → Nat}

theorem small (e : S a c d) : d=0 ∨ (a≤d ∧ d+c≤2*a) ∨ 2*a≤d := by
  induction e with
  | empty => exact .inl rfl
  | append _ _ _ ih => omega

theorem gen (lo : a≤d) (hi : d+c≤2*a) : S a c d :=
  Nat.zero_add d ▸ S.append S.empty lo hi

theorem firstHit (b : Hit a c x y) : x=y ∨ x+a≤y := by
  obtain ⟨d,e,t⟩ := b
  have g := small e
  omega

theorem shift (l : x+a≤y) (r : y+c≤x+2*a) : Hit a c x y :=
  ⟨y-x,gen (by omega) (by omega),by omega⟩

theorem low (h : Hit a c x y) (lt : x<y) (u : y<x+2*a) : y+c≤x+2*a := by
  obtain ⟨d,g,eq⟩ := h
  have t := small g
  omega

abbrev allPts : Board := fun _ => True
abbrev init (a c : Nat) : Board := Physical.positive (S a c)

theorem rayMin (lt : c<a) (h : Nat) :
    floor a c (fun i => h≤i) = seg h (h+a) := by
  funext x; apply propext
  constructor
  · rintro ⟨p,e⟩
    refine ⟨p,?_⟩
    apply Classical.byContradiction
    intro q
    have t := e (x-a) (by omega) (shift (by omega) (by omega))
    omega
  · rintro ⟨p,t⟩
    refine ⟨p,?_⟩
    intro y g b
    have v := firstHit b
    omega

theorem rays (lt : c<a) (p : Fixed a c allPts f) :
    Fixed a c (seg 0 a) f ∧ Fixed a c (seg a (2*a)) f := by
  have b := p.bottom
  rw [show allPts=(fun i => 0≤i) by funext; simp [allPts],rayMin lt,Nat.zero_add] at b
  have d := p.minus b.toMatching
  rw [show (fun x => allPts x ∧ ¬seg 0 a x)=(fun x => a≤x) by
    funext x; apply propext; simp [allPts,seg]] at d
  have q := d.bottom
  rw [rayMin lt,show a+a=2*a by omega] at q
  exact ⟨b,q⟩

theorem positiveMin (hc : 0<c) (lt : c<a) :
    floor a c (init a c) = seg a (2*a-c+1) := by
  funext x; apply propext
  constructor
  · rintro ⟨⟨px,g⟩,v⟩
    cases g with
    | empty => omega
    | @append n k q l r =>
      by_cases b : n=0
      · unfold seg; omega
      have e := v n ⟨by omega,q⟩ ⟨k,gen l r,rfl⟩
      omega
  · rintro ⟨u,v⟩
    exact ⟨⟨by omega,gen u (by omega)⟩,by
      rintro y ⟨t,g⟩ b
      have e := firstHit b
      have m := small g
      omega⟩

theorem second (hc : 0<c) (lt : c<a) :
    floor a c (fun x => init a c x ∧ ¬seg a (2*a-c+1) x) =
      seg (2*a) (min (3*a) (4*a-2*c+1)) := by
  let R := fun x => init a c x ∧ ¬seg a (2*a-c+1) x
  have big : ∀ y, R y → 2*a≤y := by
    rintro y ⟨⟨e,s⟩,t⟩
    unfold seg at t
    have b := small s
    omega
  funext x; apply propext
  constructor
  · rintro ⟨q,v⟩
    refine ⟨big _ q,?_⟩
    have b : x≤4*a-2*c := by
      obtain ⟨⟨z,s⟩,_⟩ := q
      cases s with
      | empty => omega
      | @append n k g l r =>
        by_cases h : 2*a≤n
        · have t := v n ⟨⟨by omega,g⟩,by unfold seg; omega⟩ ⟨k,gen l r,rfl⟩
          omega
        have t := small g
        omega
    by_cases e : 3*a≤x
    · have t := v (x-a) ⟨⟨by omega,(member (c:=c) (a:=a) ⟨hc,lt,by omega⟩ _).mpr
        (by omega)⟩,by unfold seg; omega⟩ (shift (by omega) (by omega))
      omega
    omega
  · rintro ⟨l,r⟩
    have g : S a c x := by
      let u := min (2*a-c) (x-a)
      have e := S.append (gen (a:=a) (c:=c) (d:=u) (by unfold u; omega)
        (by unfold u; omega)) (g:=x-u) (by unfold u; omega) (by unfold u; omega)
      rwa [Nat.add_sub_cancel' (by unfold u; omega)] at e
    exact ⟨⟨⟨by omega,g⟩,by unfold seg; omega⟩,by
      intro y hy t
      have b := big _ hy
      have e := firstHit t
      omega⟩

theorem levels (hc : 0<c) (lt : c<a) (p : Fixed a c (init a c) f) :
    a%2=0 ∧ 2*c≤a ∧ Fixed a c (seg a (2*a-c+1)) f ∧
      Fixed a c (seg (2*a) (3*a)) f := by
  have b := p.bottom
  rw [positiveMin hc lt] at b
  have q := (p.minus b.toMatching).bottom
  rw [second hc lt] at q
  have t := even q.toMatching
  have e : 2*c≤a := by omega
  rw [show min (3*a) (4*a-2*c+1)=3*a by omega] at q
  exact ⟨by omega,e,b,q⟩

end Fixed
