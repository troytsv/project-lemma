module

public import Lemma034.TwoBands

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}
variable {J g : Nat} {T G : Pool}

namespace Layout
variable (t : Layout E W T J g)
include t

theorem shortPair (u : bands J E W p) (v : bands J E W q)
    (z : ¬bands J E W (p+q)) : shift (24*J) E p := by
  have := t.positive
  have n : 24*J≤q := by
    rcases v with rfl|⟨i,_,b⟩|⟨i,_,b⟩|b
    · exact False.elim (z u)
    all_goals omega
  have b : p+q<54*J := Nat.lt_of_not_ge fun k => z (.inr (.inr (.inr k)))
  rcases u with rfl|e|⟨j,_,e⟩|e
  · exact False.elim (z (by rwa [Nat.zero_add]))
  · exact e
  all_goals omega

theorem holes : target (bands J E W) i ↔ shift (48*J) T i := by
  constructor
  · rintro ⟨⟨p,q,u,v,rfl⟩,l⟩
    obtain ⟨a,b,rfl⟩ := t.shortPair u v l
    obtain ⟨c,e,rfl⟩ := t.shortPair v u (by rwa [Nat.add_comm])
    refine ⟨a+c,(t.sums _ _ b e).mpr (fun f => l ?_),by omega⟩
    exact .inr (.inr (.inl ⟨_,f,by omega⟩))
  rintro ⟨j,w,rfl⟩
  have := t.tRange w
  obtain ⟨a,c,b,e,rfl⟩ := t.prescribed j w
  refine ⟨⟨24*J+a,24*J+c,.inr (.inl ⟨_,b,rfl⟩),.inr (.inl ⟨_,e,rfl⟩),by omega⟩,?_⟩
  rw [t.highBand (by omega)]
  exact (t.sums _ _ b e).mp w

theorem labels : first (bands J E W) (24*J+g) p ↔ shift (24*J) E p := by
  have := t.edge
  constructor
  · rintro ⟨u,a,b⟩
    rcases u with e|e|⟨j,_,e⟩|e
    · omega
    · exact e
    all_goals omega
  rintro ⟨j,v,rfl⟩
  exact ⟨.inr (.inl ⟨_,v,rfl⟩),by omega,by have := t.bd _ v; omega⟩

theorem linked (u : E p) (v : T i) :
    link (bands J E W) (24*J+p) (48*J+i) ↔ hits E p i := by
  have := t.tRange v
  have := t.low _ u
  constructor
  · rintro ⟨j,b,z⟩
    have k := (t.lowBand (i:=i-p) (by omega)).mp (by
      rwa [show 24*J+(i-p)=j by omega])
    exact ⟨i-p,k,by omega⟩
  rintro ⟨j,b,e⟩
  exact ⟨24*J+j,.inr (.inl ⟨_,b,rfl⟩),by omega⟩
end Layout
end Chomp.Band
