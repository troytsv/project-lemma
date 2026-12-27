import StableFibre
import StableFibreLevel

/-! An unbounded family in a fixed group, with one faulty square.
    The first level is 1 and each new height is three times the previous one. -/

namespace AbelianFour.Stability.Level
open AbelianTriple AbelianFour.Literal Finset FibreStep

def A : Board := ((0,1),0)
def B : Board := ((1,0),0)

lemma axes : Plane A B ∧ layer 0 rows = square 0 A B := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def Below (R : Finset Board) (k : ℤ) : Prop :=
  0 < k ∧ ∀ x ∈ R, 0 ≤ x.2 ∧ x.2+x.2 < k

variable {R : Finset Board} {k : ℤ}

lemma Below.grow (h : Below R k) (D : Finset Point) :
    Below (R ∪ layer k D) (3*k) := by
  obtain ⟨pos,b⟩ := h
  refine ⟨by omega,?_⟩
  intro x hx
  rcases mem_union.mp hx with r|d
  · have := b x r
    omega
  · rw [layer_height d]
    omega

lemma Below.apart (h : Below R k) (D : Finset Point) : Disjoint R (layer k D) := by
  apply disjoint_left.mpr
  intro x hx hd
  have := h.2 x hx
  rw [layer_height hd] at this
  omega

private lemma height_sum {V : Finset Board} {w : Board} (hw : w ∈ sums V (layer 0 rows)) :
    ∃ x ∈ V, w.2=x.2 := by
  obtain ⟨x,hx,v,hv,rfl⟩ := mem_sums.mp hw
  refine ⟨x,hx,?_⟩
  change x.2+v.2=x.2
  rw [layer_height hv,add_zero]

lemma Below.outputs (h : Below R k) (D : Finset Point) :
    Disjoint (sums R (layer 0 rows)) (sums (layer k D) (layer 0 rows)) := by
  apply disjoint_left.mpr
  intro w hw hd
  obtain ⟨x,hx,ex⟩ := height_sum hw
  obtain ⟨y,hy,ey⟩ := height_sum hd
  have := h.2 x hx
  rw [layer_height hy] at ey
  omega

lemma Below.free_union (h : Below R k) {D : Finset Point} (ap : Free R) (fd : Free D) :
    Free (R ∪ layer k D) := by
  have side {x : Board} (hx : x ∈ R ∪ layer k D) :
      (x ∈ R ∧ 0 ≤ x.2 ∧ x.2+x.2 < k) ∨ (x ∈ layer k D ∧ x.2=k) :=
    (mem_union.mp hx).imp (fun m => ⟨m,h.2 _ m⟩) (fun m => ⟨m,layer_height m⟩)
  intro x hx y hy z hz eq
  have e : x.2+z.2=y.2+y.2 := congrArg (Prod.snd : Board → ℤ) eq
  rcases side hx with ⟨p,px⟩|⟨p,px⟩ <;>
    rcases side hy with ⟨q,qy⟩|⟨q,qy⟩ <;>
      rcases side hz with ⟨r,rz⟩|⟨r,rz⟩
  · exact ap x p y q z r eq
  all_goals first | exact layer_free k fd x p y q z r eq | omega

lemma reversed : (sums shifts rows).card = 8 := by
  have e : sums shifts rows = sums rows shifts := by
    ext z
    rw [mem_sums,mem_sums]
    constructor <;> rintro ⟨x,hx,y,hy,rfl⟩ <;> exact ⟨y,hy,x,hx,add_comm _ _⟩
  rw [e]
  exact eight_sums.2.2.2.2.2.1

lemma stack (r : ℕ) :
    ∃ (k : ℤ) (R : Finset Board), Below R k ∧ Free R ∧ R.card = 4*r ∧
      (sums R (layer 0 rows)).card = 2*R.card := by
  induction r with
  | zero =>
    refine ⟨1,∅,?_,?_,?_,?_⟩ <;> simp [Below, Free, sums]
  | succ r ih =>
    obtain ⟨k,R,h,free,n,e⟩ := ih
    refine ⟨3*k,R ∪ layer k shifts,h.grow shifts,h.free_union free eight_sums.2.1,?_,?_⟩
    · rw [card_union_of_disjoint (h.apart shifts),layer_card,eight_sums.2.2.2.1,n]
      omega
    · rw [union_sums,card_union_of_disjoint (h.outputs shifts),e,layer_sums,reversed,
        card_union_of_disjoint (h.apart shifts),layer_card,eight_sums.2.2.2.1]
      omega

/-- At excess one, even with an arbitrarily large retained part, the four
faulty rows must all be removed. The ambient group and T are fixed. -/
theorem sharp_family (r : ℕ) :
    let T := layer 0 rows
    Plane A B ∧ T = square 0 A B ∧ Free T ∧ T.card = 4 ∧
    ∃ S R : Finset Board, Free S ∧ S.card = 4*(r+1) ∧
      (sums S T).card = 2*S.card+1 ∧ R ⊆ S ∧ R.card = 4*r ∧
      (sums R T).card = 2*R.card ∧
      ∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R ∧ 4 ≤ S.card-U.card := by
  intro T
  have ft : Free T := layer_free 0 eight_sums.1
  have ct : T.card = 4 := (layer_card 0 rows).trans nine_sums.2.1
  obtain ⟨k,R,h,free,n,e⟩ := stack r
  let P := layer k rows
  have fp : Free P := layer_free k eight_sums.1
  have np : P.card = 4 := (layer_card k rows).trans nine_sums.2.1
  have bp : (sums P T).card = 9 := (layer_sums k rows rows).trans nine_sums.2.2.2.1
  have out : Retains P T ∅ := by
    have bad : (sums P T).card ≠ 2*P.card := by omega
    have et : T = square 0 A B := axes.2
    rw [et] at bad ⊢
    exact discard_small fp 0 axes.1 np.le bad
  have full := Retains.join free fp ft (by omega) (h.apart rows) (h.outputs rows)
    (keep_all e) out
  rw [union_empty] at full
  have total : (R ∪ P).card = 4*(r+1) := by
    rw [card_union_of_disjoint (h.apart rows),np,n]
    omega
  refine ⟨axes.1,axes.2,ft,ct,R ∪ P,R,h.free_union free eight_sums.1,total,
    ?_,full.sub,n,e,?_⟩
  · rw [union_sums,card_union_of_disjoint (h.outputs rows),bp,e,total,n]
    omega
  · intro U sub ok
    have inside := full.greatest U sub ok
    have := card_le_card inside
    exact ⟨inside,by omega⟩

end AbelianFour.Stability.Level
