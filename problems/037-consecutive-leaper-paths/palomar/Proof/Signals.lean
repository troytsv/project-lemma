module

public import Proof.Across
public import Proof.Twist

@[expose] public section

namespace Thin.Fold
open Across

/-- f and g below are the two left-hand flags. On the other side they
    both change precisely when m is odd. -/
structure Flags (r t a z f g : Int) : Prop where
  u : 0≤f
  u' : f≤1
  v : 0≤g
  v' : g≤1
  diff : z%2=(g-f)%2
  first : a=0 → t<r-2 → f=1
  second : a=1 → g=r%2
  third : t=r-2 → f=0 ∧ g=(r+1)%2
  fourth : t=r-3 → r%2=0 → f=1

variable {r t a p z u v : Int}

theorem Params.flags (R : Params r t a) (z : Int)
    (three : t=r-2 → z%2=(r+1)%2)
    (four : t=r-3 → r%2=0 → a=1 → z%2=1) :
    ∃ f g, Flags r t a z f g := by
  obtain ⟨_,_,_,_,_,_⟩ := R
  by_cases h : t=r-2
  · have := three h
    refine ⟨0,(r+1)%2,?_⟩
    constructor <;> intros <;> omega
  by_cases l : a=0
  · refine ⟨1,(z+1)%2,?_⟩
    constructor <;> intros <;> omega
  refine ⟨(r-z)%2,r%2,?_⟩
  constructor
  all_goals intros; omega

theorem simple_rate (lo : 0≤p) (hi : p≤1)
    (hu : 0≤u) (hu' : u≤1) (hv : 0≤v) (hv' : v≤1)
    (par : ((r+2-p)/2)%2=(v-u)%2) : Meter r p u v (beat p) := by
  refine ⟨lo,hi,hu,hu',hv,hv',?_,?_,?_,?_,?_,?_,?_⟩
  · intro k _ _
    unfold beat bit; split <;> omega
  · unfold beat bit; split <;> omega
  · intro; unfold beat bit; split <;> omega
  · intro; unfold beat bit; split <;> omega
  · intro; unfold beat bit; split <;> omega
  · intro h _; unfold beat bit; split <;> omega
  refine ⟨fun k => (k+1-p)/2, by dsimp only;omega,by dsimp only;omega,?_⟩
  intro k _ _
  dsimp only [beat,bit]
  split <;> omega

theorem Params.simple (R : Params r t a) (h : r%2=1 ∨ t=1)
    (noTwist : t=r-2 → r%4=3) : Equipped r t a := by
  have ⟨hr,tp,tl,al,ah,_⟩ := R
  obtain ⟨u,v,H⟩ := R.flags ((r+2-a)/2) (by intro e; have := noTwist e; omega)
    (by intros;omega)
  have du := H.diff
  refine ⟨u,v,beat a,beat ((a+1-t)%2),?_⟩
  refine ⟨?_,simple_rate al ah H.u H.u' H.v H.v' du,
    simple_rate (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_,
    H.first,H.second,H.third,H.fourth,?_⟩
  · rcases h with odd|rfl
    · have A := bands 0 (r+1) t ((a+1-t)%2) tp (by omega)
      rw [show ((a+1-t)%2+1-t)%2=a by omega] at A
      exact A
    apply (Patch.singles _).same (fun _ => Iff.rfl)
    intro x good
    unfold region at good
    simp only [tips,beat,bit]
    rw [ite_eq_left (show x.2=1-1 by omega),ite_eq_left (show x.2=0 by omega),
      ite_eq_left (show x.1%2=a by omega),ite_eq_left (show x.1%2=(a+1-1)%2 by omega)]
    rfl
  · rcases h with e|e <;> omega
  intros
  omega

theorem Params.twisted (R : Params r t a) (tight : t=r-2) (flip : r%4=1) :
    Equipped r t a := by
  obtain ⟨hr,tp,tl,al,ah,third⟩ := R
  obtain rfl := third tight
  have lo : 5≤t := by omega
  have odd : t%2=1 := by omega
  let e := fun k => bit (k%2=0 ∧ k≠t-1)
  let f := fun k : Int => bit (k%2=0) + bit (k=0)
  have l : Count e 0 (r+1) (0-0) := by
    refine ⟨fun k => (k+1)/2 - bit (k>t-1),?_,?_,?_⟩
    · dsimp only [bit];split <;> omega
    · dsimp only [bit];split <;> omega
    intro k _ _
    dsimp only [e,bit]
    split <;> split <;> split <;> omega
  have q : Count f 0 (r+1) (0-0) := by
    refine ⟨fun k => (k+1)/2 + bit (k>0),by decide,?_,?_⟩
    · dsimp only [bit];split <;> omega
    intro k _ _
    dsimp only [f,bit]
    split <;> split <;> split <;> split <;> omega
  refine ⟨0,0,e,f,?_⟩
  refine ⟨?_,?_,?_,by intros; omega,by intros;omega,by intros;omega,by intros;omega,by intros;omega⟩
  · rw [show (0+1-t)%2=0 by omega,show r+1=t+3 by omega]
    exact twist t lo odd
  · refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,l⟩
    all_goals intros; dsimp only [e,bit] <;> split <;> omega
  rw [show (0+1-t)%2=0 by omega]
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,q⟩
  all_goals intros; dsimp only [f,bit] <;> split <;> split <;> omega

end Thin.Fold
