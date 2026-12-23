module

public import Lemma029.Kneser
public import Lemma029.Steps

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

structure Label where
  size : ℕ
  deg : ℕ
  ok : realizes size deg

namespace Label

def I (m : ℕ) (h : 0 < m := by decide) : Label :=
  ⟨m,1,Fin m,inferInstance,⟨⟨0,h⟩⟩,Fintype.card_fin m,Eq,by simpa using diagGood (Fin m)⟩

def K (m : ℕ) (h : 2 ≤ m := by decide) : Label :=
  ⟨m,m-1,Fin m,inferInstance,⟨⟨0,by omega⟩⟩,Fintype.card_fin m,clique (Fin m),by
    rw [Nat.cast_sub (show 1≤m by omega),Nat.cast_one]
    simpa using cliqueGood (Fin m) (by simp; omega)⟩

def J (m : ℕ) (h : 5 ≤ m := by decide) : Label :=
  ⟨m.choose 2,2*(m-2),Pair m,inferInstance,
    ⟨edge ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)⟩,cardPair m,touch,by
      rw [Nat.cast_mul,Nat.cast_sub (show 2≤m by omega),Nat.cast_ofNat]
      exact Rule.good .meet h⟩

def D (m k : ℕ) (h : 2*k ≤ m := by decide) : Label :=
  ⟨m.choose k,(m-k).choose k,Piece m k,inferInstance,
    Fintype.card_pos_iff.mp (by simp only [Piece,Fintype.card_finset_len,Fintype.card_fin]
                                exact Nat.choose_pos (by omega)),
    by simp [Piece],separated,sepGood h⟩

def prod (a b : Label) : Label where
  size := a.size*b.size
  deg := a.deg*b.deg
  ok := by
    obtain ⟨A,u,wa,e,R,g⟩ := a.ok
    obtain ⟨B,v,wb,h,S,l⟩ := b.ok
    refine ⟨A × B,inferInstance,inferInstance,?_,times R S,?_⟩
    · rw [Fintype.card_prod,e,h]
    · rw [Nat.cast_mul]; exact g.timesGood l

def M (p r : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (sz : S.card = r)
    (lo : 0 < r) (hi : r < p) (z : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (cl : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) : Label :=
  ⟨p,r,ZMod p,inferInstance,inferInstance,ZMod.card p,torus S,by
    rw [← sz]
    exact stepGood (by omega) (by omega) z neg cl⟩

def p13 : Label := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact M 13 6 {1,3,4,9,10,12} (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def p31 : Label := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact M 31 10 {1,2,4,8,15,16,23,27,29,30} (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def p43 : Label := by
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  exact M 43 6 {1,6,7,36,37,42} (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Label

structure Example where
  rule : Rule
  n : ℕ
  a : Label
  b : Label

def valN (d : Rule) (n : ℕ) : ℕ := match d with
  | .meet => 2*(n-2)
  | .disj => (n-2).choose 2

theorem exactVal (d : Rule) (n : ℕ) (hn : 5≤n) : (valN d n:ℝ) = d.val n := by
  cases d
  · simp [valN,Rule.val,Nat.cast_sub (by omega : 2≤n)]
  · have e : ((n-2).choose 2 : ℝ)*2 = (n-2:ℝ)*(n-3) := by
      have eq : (n-3+1) * (n-3) = (n-3+1).choose 2 * 2 := by
        simpa using Nat.add_one_mul_choose_eq (n-3) 1
      rw [show n-3+1=n-2 by omega] at eq
      have h : ((n-2).choose 2 : ℝ)*2 = ((n-2:ℕ):ℝ)*((n-3:ℕ):ℝ) := by exact_mod_cast eq.symm
      rw [Nat.cast_sub (by omega : 2≤n),Nat.cast_sub (by omega : 3≤n)] at h
      push_cast at h; exact h
    simp only [valN,Rule.val]; linarith

namespace Example
def test (x : Example) : Bool :=
  let d := valN x.rule x.n
  decide (5 ≤ x.n ∧ 2*x.a.size*x.b.size = d*x.a.deg*x.b.deg ∧
    (x.n-1)*(x.a.deg+x.b.size) ≠ 2*x.a.size+d*x.b.deg)

def order (x : Example) := x.n*x.a.size+x.n.choose 2*x.b.size

theorem valid (x : Example) (ok : x.test = true) : Nut19.ExistsNutOfOrder x.order := by
  obtain ⟨A,u,wa,e,R,g⟩ := x.a.ok
  obtain ⟨B,v,wb,h,S,l⟩ := x.b.ok
  simp only [test,decide_eq_true_eq] at ok
  obtain ⟨hn,b,d⟩ := ok
  unfold order
  rw [← e,← h]
  apply construction x.rule hn g l
  · rw [balanced,e,h,← exactVal x.rule x.n hn]; exact_mod_cast b
  · rw [distinct,e,h,← exactVal x.rule x.n hn,← Nat.cast_one (R:=ℝ),
      ← Nat.cast_sub (by omega : 1≤x.n)]
    exact_mod_cast d
end Example

end NutInc
