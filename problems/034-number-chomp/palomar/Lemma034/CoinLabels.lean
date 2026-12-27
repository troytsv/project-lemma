module

public import Lemma034.Faces

@[expose] public section

namespace Chomp.Chain

/-- Input edge list. Repeated edges are harmless. -/
structure Arena where
  n : Nat
  m : Nat
  vertex : Nat → Bool → Nat
  bound : ∀ e, e<m → ∀ s, vertex e s<n
  simple : ∀ e, e<m → vertex e false ≠ vertex e true

inductive Coin where
  | play (i : Nat)
  | ask (h : Nat)
  | check (h : Nat) (s face : Bool)
  deriving DecidableEq

namespace Arena
open Coin Numbers Series Box
variable {K : Arena} {i j h k : Nat} {s t u v : Bool} {a b : Coin} {W : Pool}

def endAt (K : Arena) (h : Nat) (s : Bool) := K.vertex (h/2) s

theorem endOk (p : h<2*K.m) (s : Bool) : K.endAt h s<K.n :=
  K.bound (h/2) (by omega) s

def valid (K : Arena) : Coin → Prop
  | play i => i<K.n
  | ask h | check h _ _ => h<2*K.m

def val : Bool → Nat | false => 0 | true => 1

def index (K : Arena) : Coin → Nat
  | play i => i
  | ask h => K.n+5*h
  | check h s b => K.n+5*h+1+2*val s+val b

def on (K : Arena) : Coin → Coin → Prop
  | play _, play _ => False
  | play _, ask _ | ask _, play _ => True
  | ask h, ask k => h%2=k%2
  | play i, check h s b | check h s b, play i => b=false ∧ i=K.endAt h s
  | check h _ _, ask k | ask k, check h _ _ => h=k
  | check h _ _, check k _ _ => h=k

def start : Coin → Prop
  | play _ => True
  | ask h => h%2=0
  | check _ _ _ => False

def slots (K : Arena) := K.n+10*K.m

theorem bounded (g : K.valid a) : K.index a<K.slots := by
  unfold slots
  cases a with
  | play i => simp only [valid] at g; simp only [index]; omega
  | ask h => simp only [valid] at g; simp only [index];omega
  | check h s b => cases s <;> cases b <;> simp only [index,val,valid] at * <;> omega

theorem locate (g : i<K.slots) : ∃ a,K.valid a ∧ i=K.index a := by
  by_cases p : i<K.n
  · exact ⟨play i,p,rfl⟩
  let h := (i-K.n)/5
  unfold slots at g
  have k : h<2*K.m := by unfold h;omega
  have w : i=K.n+5*h ∨ i=K.n+5*h+1 ∨ i=K.n+5*h+2 ∨
      i=K.n+5*h+3 ∨ i=K.n+5*h+4 := by unfold h;omega
  rcases w with q|q|q|q|q
  · exact ⟨ask h,k,q⟩
  · exact ⟨check h false false,k,q⟩
  · exact ⟨check h false true,k,q⟩
  · exact ⟨check h true false,k,q⟩
  · exact ⟨check h true true,k,q⟩

theorem unique (p : K.valid a) (q : K.valid b)
    (e : K.index a=K.index b) : a=b := by
  have le (t : Bool) : val t≤1 := by cases t <;> decide
  cases a with
  | play i =>
    cases b with
    | play j => exact congrArg play e
    | ask k => simp only [valid,index] at *;omega
    | check k s d => simp only [valid,index] at *;omega
  | ask h =>
    cases b with
    | play j => simp only [valid,index] at *;omega
    | ask k => simp only [index] at e; exact congrArg ask (by omega)
    | check k s d =>
      have := le s; have := le d; simp only [index] at e; by_cases h' : h≤k <;> omega
  | check h u v =>
    have t := le u
    have w := le v
    cases b with
    | play j => simp only [valid,index] at *;omega
    | ask k => simp only [index] at e;by_cases h' : h<k <;> omega
    | check k s d =>
      have := le s
      have := le d
      simp only [index] at e
      have inv {x y : Bool} (a : val x=val y) : x=y := by
        cases x <;> cases y <;> simp [val] at *
      have r : h=k := by omega
      have y : u=s := inv (by omega)
      have z : v=d := inv (by omega)
      rw [r,y,z]

theorem rev (p : K.on a b) : K.on b a := by
  cases a <;> cases b <;> simp only [on] at * <;> first | exact p | exact p.symm

def net (K : Arena) : Net where
  n := K.slots
  head x := ∃ a,K.valid a ∧ x=K.index a ∧ start a
  link x y := ∃ a b,K.valid a ∧ K.valid b ∧ x=K.index a ∧ y=K.index b ∧ K.on a b
  rev m := by
    obtain ⟨a,b,r,t,h,k,l⟩ := m
    exact ⟨b,a,t,r,k,h,rev l⟩

abbrev game (K : Arena) : Graph := K.net.graph
def live (K : Arena) (W : Pool) (a : Coin) := W (K.index a)
def up (K : Arena) (W : Pool) (a : Coin) := K.net.lit W (K.index a)
def after (K : Arena) (W : Pool) (a : Coin) := drop W (K.index a)

theorem heads (p : K.valid a) : K.up K.game.allVars a ↔ start a := by
  rw [up,Net.initial (D:=K.net) (K.bounded p)]
  exact ⟨fun ⟨_,q,e,s⟩ => unique p q e ▸ s, fun h => ⟨a,p,rfl,h⟩⟩

theorem face (p : K.valid a) (q : K.valid b) (e : a≠b) (t : K.live W b) :
    K.up (K.after W b) a ↔ (K.up W a ↔ ¬K.on a b) := by
  have ne : K.index a≠K.index b := fun r => e (unique p q r)
  have l : K.net.link (K.index a) (K.index b) ↔ K.on a b := by
    constructor
    · rintro ⟨x,y,g,h,u,v,w⟩
      have r := unique p g u
      have z := unique q h v
      rwa [r,z]
    exact fun s => ⟨a,b,p,q,rfl,rfl,s⟩
  exact (K.net.flip (K.bounded p) (K.bounded q) ne t).trans (iff_congr Iff.rfl (not_congr l))

theorem still (p : K.valid a) (q : K.valid b) (W : Pool) :
    K.live (K.after W b) a ↔ K.live W a ∧ a≠b :=
  ⟨fun h => ⟨h.1,fun e => h.2 (e ▸ rfl)⟩,fun h => ⟨h.1,fun e => h.2 (unique p q e)⟩⟩

theorem move (K : Arena) (W : Pool) : K.game.cold W ↔
    ¬∃ a,K.valid a ∧ K.live W a ∧ K.up W a ∧ K.game.cold (K.after W a) := by
  rw [Graph.play]
  apply not_congr
  constructor
  · rintro ⟨i,p,w,u,l⟩
    obtain ⟨a,h,rfl⟩ := locate (K:=K) p
    exact ⟨a,h,w,u,l⟩
  · exact fun ⟨a,h,w,u,l⟩ => ⟨_,bounded h,w,u,l⟩

theorem smaller (p : K.valid a) (w : K.live W a) :
    num K.slots (K.after W a)<num K.slots W :=
  strict_size (fun _ h => h.1) w (fun t => t.2 rfl) (bounded p)

end Arena
end Chomp.Chain
