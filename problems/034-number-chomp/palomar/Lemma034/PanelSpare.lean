module

public import Lemma034.PanelReply

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

def Spare (S U : Pool) (a : Nat) :=
  low S U a ∧ ∀ i, safe U i → above S a i → i=a

theorem Spare.stays (g : Numerical S m) (a : Spare S U p)
    (d : Down S U N) (s : safe U i) (e : i≠p) :
    Spare S (remove S U i) p :=
  ⟨(low_cut g ⟨d.sub s.1,s.2⟩ _ _).mpr ⟨a.1,Ne.symm e⟩,
   fun j h => a.2 j ⟨h.1.1,h.2⟩⟩

theorem swap (g : Numerical S m) (d : Down S U N) (a : Spare S U p) (b : Spare S U q)
    (w : Losing S (remove S U p)) : Losing S (remove S U q) := by
  generalize hn : num N U=k
  induction k using Nat.strongRecOn generalizing U p q with
  | ind k ih =>
    by_cases pq : p=q
    · rwa [← pq]
    apply ((d.cut g q).play g).mpr
    rintro ⟨i,h,z⟩
    have t : safe U i := ⟨h.1.1,h.2⟩
    by_cases pi : i=p
    · subst i
      rw [exchange_moves] at z
      have v : safe (remove S U p) q :=
        ⟨⟨b.1.2,fun r => pq (under b.1.1 a.1.1.1 r).symm⟩,b.1.1.1.2⟩
      exact losing_excludes w _ v z
    have qi : i≠q := fun e => h.1.2 (e ▸ refl g q)
    rw [exchange_moves] at z
    have sm := Nat.lt_of_lt_of_eq (d.size g t) hn
    have y := ih _ sm (d.cut g i) (b.stays g d t qi) (a.stays g d t pi) z rfl
    rw [exchange_moves] at y
    exact losing_excludes w i ⟨⟨t.1,fun r => pi (a.2 i t r)⟩,t.2⟩ y

def FirstBit (S : Pool) (m : Nat) :=
  ∃ p, Spare S (apery S m) p ∧ Losing S (remove S (apery S m) p)

def Exposed (S : Pool) (m N : Nat) :=
  ∀ i, Atom S i → i≠m → ¬trigger S m N i → Spare S (apery S m) i

theorem spare_opening (r : Rail S m N) (e : Exposed S m N) (a : FirstBit S m)
    (u : Atom S i) (n : i≠m) (q : ¬trigger S m N i) :
    Refutable S N i := by
  obtain ⟨p,f,w⟩ := a
  exact reply_m r u n (swap r.g (cleared r.g r.early) f (e i u n q) w)

theorem first_n (a : FirstBit S m) : ¬Losing S (apery S m) := by
  obtain ⟨p,h,r⟩ := a
  exact fun w => losing_excludes w _ ⟨h.1.2,h.1.1.1.2⟩ r

end Chomp.Fence
