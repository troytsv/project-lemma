module

public import Lemma034.WarpSeries
public import Lemma034.Heddle
public import Lemma034.Bobbin
public import Lemma034.Twill
public import Lemma034.Davit

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
variable {h' : Block} {ε : Bool}
variable {K : Chain.Arena}
namespace Script

def semigroup (S : Script D) (m : Nat) := Band.game (scale D) m S.E S.W

theorem base (S : Script D) (e : m%2=0) (w : 78*scale D+S.edge≤m) :
    Band.Base (S.semigroup m) S.R m (54*scale D) S.lastRow :=
  (Tine.layout S).base e w

theorem across (K : Chain.Arena) {A : Grid K.net} (S : Script A)
    (m : Nat) (e : m%2=0) (w : 78*scale A+S.edge≤m) :
    ((∃ x, starts (S.semigroup m) x) ↔ K.kayles K.n K.board) ∧
    (starts (S.semigroup m) m ↔ K.kayles K.n K.board) := by
  obtain ⟨L,r⟩ := Davit.guards S
  obtain ⟨H,idc,s⟩ := Davit.traces S
  obtain ⟨k,t⟩ := Tine.markers S
  obtain ⟨w₀,M,p,a,b⟩ := Heddle.realize S.view S.view.num_cols
  exact Repeat.across (K:=K) (Tine.layout S) (Frill.parts S.view) r s t
    Frill.subset S.scales a b S.view.print m e w

theorem enough (S : Script D) (e : 80*scale D≤m) : 78*scale D+S.edge≤m := by
  have := rowBound S.edgeCell
  unfold scale at *
  omega
end Script

noncomputable def plan (K : Chain.Arena) : Script (diagram K.net) :=
  ⟨Twill.numbering _, Bobbin.names _⟩

noncomputable def stepSize (K : Chain.Arena) := scale (diagram K.net)
noncomputable def output (K : Chain.Arena) (m : Nat) := (plan K).semigroup m

theorem all_even (K : Chain.Arena) (m : Nat)
    (even : m%2=0) (wide : 80*stepSize K≤m) :
    Numerical (output K m) m ∧
    m+54*stepSize K<2*m ∧
    ¬output K m (m+54*stepSize K-1) ∧
    (∀ y, m+54*stepSize K≤y → output K m y) ∧
    ((∃ x, starts (output K m) x) ↔ K.kayles K.n K.board) ∧
    (starts (output K m) m ↔ K.kayles K.n K.board) := by
  have w := (plan K).enough wide
  have v := (plan K).base even w
  refine ⟨v.numerical,?_,v.conductor.1,v.conductor.2,
    Script.across K (plan K) m even w⟩
  have p : 0<stepSize K := (Tine.layout (plan K)).positive
  omega

noncomputable def multiplicity (K : Chain.Arena) := 80*stepSize K
noncomputable def reduction (K : Chain.Arena) := output K (multiplicity K)

theorem unrestricted (K : Chain.Arena) :
    (∃ x, 0<x ∧ reduction K x ∧
      ∃ l, ∀ k, l≤k → ¬Actual.can (reduction K) k [x]) ↔
        K.kayles K.n (fun i => i<K.n) :=
  (all_even K (80*stepSize K) (by omega) (Nat.le_refl _)).2.2.2.2.1

theorem specified (K : Chain.Arena) :
    starts (reduction K) (multiplicity K) ↔ K.kayles K.n K.board :=
  (all_even K (80*stepSize K) (by omega) (Nat.le_refl _)).2.2.2.2.2
end Chomp.Loom
