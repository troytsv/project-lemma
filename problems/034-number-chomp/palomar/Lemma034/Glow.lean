module

public import Lemma034.WarpData

@[expose] public section

namespace Chomp.Loom.Glow
open Chain Chain.Coin Box
variable {K : Arena} {a b : Coin} {i t x y : Nat}

/- Invert the five consecutive labels of each request directly. -/
def request (h : Nat) : Nat → Coin
  | 0 => ask h
  | 1 => check h false false
  | 2 => check h false true
  | 3 => check h true false
  | _ => check h true true

def decode (K : Arena) (x : Nat) : Coin :=
  if x<K.n then play x else request ((x-K.n)/5) ((x-K.n)%5)

theorem decode_index (p : K.valid a) : decode K (K.index a)=a := by
  have get (h r : Nat) (u : r<5) :
      decode K (K.n+5*h+r) = request h r := by
    unfold decode
    rw [ite_eq_right (by omega),show (K.n+5*h+r-K.n)/5=h by omega,
      show (K.n+5*h+r-K.n)%5=r by omega]
  cases a with
  | play j => exact ite_eq_left p
  | ask h => exact get h 0 (by decide)
  | check h s f =>
    cases s <;> cases f
    · exact get h 1 (by decide)
    · exact get h 2 (by decide)
    · exact get h 3 (by decide)
    · exact get h 4 (by decide)

/- The only input-edge read. Even an invalid coin cannot read beyond K.m. -/
def tip (K : Arena) (h : Nat) (s f : Bool) (i : Nat) : Bool :=
  if h/2<K.m then decide (f=false ∧ i=K.vertex (h/2) s) else false

def touch (K : Arena) : Coin → Coin → Bool
  | play _, play _ => false
  | play _, ask _ | ask _, play _ => true
  | ask h, ask k => decide (h%2=k%2)
  | play j, check h s f | check h s f, play j => tip K h s f j
  | check h _ _, ask k | ask k, check h _ _ => decide (h=k)
  | check h _ _, check k _ _ => decide (h=k)

theorem touch_right (p : K.valid a) (q : K.valid b) :
    touch K a b=true ↔ K.on a b := by
  have ends {h : Nat} (r : h<2*K.m) (s f : Bool) (j : Nat) :
      tip K h s f j=true ↔ f=false ∧ j=K.endAt h s := by
    unfold tip Arena.endAt
    rw [ite_eq_left (by omega),decide_eq_true_eq]
  cases a <;> cases b <;> simp only [touch,Arena.on] <;>
    first | exact ends p _ _ _ | exact ends q _ _ _ | simp

def initial : Coin → Bool
  | play _ => true
  | ask h => decide (h%2=0)
  | check _ _ _ => false

theorem initial_right (a : Coin) : initial a=true ↔ Arena.start a := by
  cases a <;> simp [initial,Arena.start]

theorem head_right (p : x<K.slots) : initial (decode K x)=true ↔ K.net.head x := by
  obtain ⟨a,q,rfl⟩ := Arena.locate p
  rw [decode_index q,initial_right]
  constructor
  · exact fun h => ⟨a,q,rfl,h⟩
  rintro ⟨b,r,e,h⟩
  rwa [Arena.unique q r e]

theorem link_right (p : x<K.slots) (q : y<K.slots) :
    touch K (decode K x) (decode K y)=true ↔ K.net.link x y := by
  obtain ⟨a,r,rfl⟩ := Arena.locate p
  obtain ⟨b,s,rfl⟩ := Arena.locate q
  rw [decode_index r,decode_index s,touch_right r s]
  constructor
  · exact fun h => ⟨a,b,r,s,rfl,rfl,h⟩
  rintro ⟨c,d,u,v,e,f,h⟩
  rwa [Arena.unique r u e,Arena.unique s v f]

def pair (K : Arena) (x y : Nat) : Bool :=
  if y=K.slots then initial (decode K x) else touch K (decode K x) (decode K y)

theorem pair_right (p : x<y) (q : y≤K.slots) :
    pair K x y=true ↔ Yarn.edge K.net x y := by
  have r := Nat.lt_of_lt_of_le p q
  change pair K x y=true ↔ (y=K.slots ∧ K.net.head x) ∨ (y<K.slots ∧ K.net.link x y)
  by_cases e : y=K.slots
  · simp only [pair,ite_eq_left e,head_right r]
    exact ⟨fun h => .inl ⟨e,h⟩, fun h =>
      (h.resolve_right (fun z => Nat.ne_of_lt z.1 e)).2⟩
  have d : y<K.slots := by omega
  simp only [pair,ite_eq_right e,link_right r d]
  exact ⟨fun h => .inr ⟨d,h⟩,fun h => (h.resolve_left (fun z => e z.1)).2⟩

/- Quotient and remainder decode an arbitrary slot. A padding slot or any
   slot past the grid cannot pass the strict upper triangle test. -/
def incident (K : Arena) (i t : Nat) : Bool :=
  let x := t/(K.slots+1)
  let y := t%(K.slots+1)
  decide (x<y ∧ (i=x ∨ i=y)) && pair K x y

theorem incident_right (K : Arena) (i t : Nat) :
    incident K i t=true ↔ Yarn.base K.net i t := by
  let x := t/(K.slots+1)
  let y := t%(K.slots+1)
  have small : y≤K.slots := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have slot : t=Yarn.slot K.slots x y := by
    unfold Yarn.slot x y
    rw [Nat.mul_comm,Nat.div_add_mod]
  change (decide (x<y ∧ (i=x ∨ i=y)) && pair K x y)=true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun ⟨⟨lt,j⟩,h⟩ => ⟨x,y,lt,small,slot,j,(pair_right lt small).mp h⟩
  rintro ⟨u,v,lt,w,e,j,h⟩
  obtain ⟨rfl,rfl⟩ := Yarn.distinct small w (slot.symm.trans e)
  exact ⟨⟨lt,j⟩,(pair_right lt small).mpr h⟩

def degree (K : Arena) (i : Nat) : Nat :=
  tot (Yarn.width K.slots) fun t => if incident K i t then 1 else 0

theorem degree_right (K : Arena) (i : Nat) :
    degree K i=num (Yarn.width K.net.n) (Yarn.base K.net i) := by
  apply Box.same
  intro t _
  split <;> rename_i h
  · exact (hit ((incident_right K i t).mp h)).symm
  · exact (miss (fun e => h ((incident_right K i t).mpr e))).symm

/- Only the diagonal slot needs a count. -/
def light (K : Arena) (i t : Nat) : Bool :=
  incident K i t || (decide (t=Yarn.slot K.slots i i) &&
    decide (degree K i%2≠Yarn.target K.net i))

theorem light_right (K : Arena) (i t : Nat) :
    light K i t=true ↔ (frame K.net).on i t := by
  change light K i t=true ↔ Yarn.wire K.net i t
  unfold light Yarn.wire
  rw [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    incident_right,degree_right]
  rfl

def switches (K : Arena) : Switches (frame K.net) where
  light := light K
  right i _ t := light_right K i t

theorem outside (hi : i≤K.net.n) (ht : (frame K.net).count≤t) :
    (switches K).light i t=false := by
  cases e : (switches K).light i t with
  | false => rfl
  | true =>
    obtain ⟨x,y,xy,b,rfl,_⟩ := Yarn.shape hi ((switches K).right i hi t |>.mp e)
    exact False.elim (Nat.not_lt_of_le ht (Yarn.inside (Nat.le_trans xy b) b))

/- One isolated vertex. Its edge to the switch also requires a diagonal
   correction there. Slot 4 is padding and 5 is already past the width. -/
example :
    let A : Arena := ⟨1,0,fun _ _ => 0,by intros; omega,by intros; omega⟩
    let f := (switches A).light
    f 0 0=false ∧ f 0 1=true ∧ f 1 1=true ∧ f 1 2=false ∧
      f 1 3=true ∧ f 1 4=false ∧ f 1 5=false := by decide

/- Both copies of one edge. Changing only the face or endpoint must
   change the incidence, and h=2 would index the first absent edge. -/
example :
    let A : Arena := ⟨2,1,fun _ b => if b then 1 else 0,
      by intro _ _ b; cases b <;> decide,by intro _ _; decide⟩
    let f := (switches A).light
    f 0 3=true ∧ f 0 4=false ∧ f 0 5=false ∧ f 0 8=true ∧
      f 1 18=true ∧ tip A 2 false false 0=false := by decide

end Chomp.Loom.Glow
