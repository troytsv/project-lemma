module

public import Lemma034.WeftRobust

@[expose] public section

namespace Chomp.Repeat
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4 Sparse
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
open Table Screen

def scales (J d : Nat) (E W T : Pool) (P : Bool → Pool) :=
  palette (bands J E W) (shift (24*J) E) J (24*J+d) (panes (24*J) P) (num (6*J) T)

theorem across {C D E W T X M G V : Pool} {J d a : Nat}
    {f g w v h k idc : Nat → Nat} {P Y : Bool → Pool}
    {L H : Nat → Nat → Int} {K : Chain.Arena}
    (t : Layout E W T J d) (q : Parts E T G d P Y) (gu : Screen.Guards E T V L)
    (ca : Traces E T V H idc) (ma : Markers E W G k) (s : ∀ r, V r → G r)
    (z : scales J d E W T P)
    (u : Roster E T C D J f g w) (o : Ordinary E C D X M f h)
    (c : Print E X C J a K.net v) :
    ∀ m, m%2=0 → 78*J+d≤m →
    ((∃ x, 0<x ∧ game J m E W x ∧ ∃ l, ∀ n, l≤n → ¬can (game J m E W) n [x]) ↔
        K.kayles K.n (fun i => i<K.n)) ∧
    ((0<m ∧ game J m E W m ∧ ∃ l, ∀ n, l≤n → ¬can (game J m E W) n [m]) ↔
        K.kayles K.n (fun i => i<K.n)) := by
  intro m e r
  have l : Site (game J m E W) E W T J d m := ⟨t,rfl,e,r⟩
  obtain ⟨F,deck⟩ := u.deck l o
  have rs := robust (R:=bands J E W) (A:=shift (24*J) E) (J:=J)
    (h:=24*J+d) (P:=panes (24*J) P) (by rw [t.number];exact z)
  exact t.allOpenings e r (gu.finish t ca ma s q) (u.odd t) rs deck (c.toGame l u.left)
end Chomp.Repeat
