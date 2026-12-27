module

public import Proof.Blocks
public import Proof.Signals

@[expose] public section

namespace Thin.Fold
namespace Across

/-- Two initial rows and a terminal even number of rows use transverse
    pairs. The block between them contributes an even number of ends. -/
def rate (b p : Int) (g : Int → Int) := mix b (mix 2 (beat p) g) (beat p)

structure Centre (b p : Int) (g : Int → Int) : Prop where
  val : ∀ k, 2≤k → k<b → 0≤g k ∧ g k≤2 ∧ (k%2≠p → g k=0)
  count : Count g 2 b 0

variable {r b p u v : Int} {g : Int → Int}

theorem Centre.blank : Centre b p blank := by
  constructor
  · intro k _ _
    unfold Thin.Fold.blank
    omega
  exact ⟨fun _ => 0,rfl,rfl,fun _ _ _ => rfl⟩

theorem Centre.sparks (h : 5≤b) : Centre b 0 sparks := by
  constructor
  · intro k _ _
    unfold Thin.Fold.sparks
    split
    · split <;> omega
    omega
  refine ⟨fun k => bit (3≤k ∧ k≤4), by decide,?_,?_⟩
  · dsimp only [bit];split <;> omega
  intro k _ _
  dsimp only [bit,Thin.Fold.sparks]
  split <;> split <;> split
  all_goals (try split) <;> omega

def dots (k : Int) : Int := if k%2=0 then 2 else 0

theorem Centre.dots : Centre b 0 dots := by
  constructor
  · intro k _ _
    unfold Across.dots;split <;> omega
  refine ⟨fun _ => 0,rfl,rfl,?_⟩
  intro k _ _
  dsimp only [Across.dots]
  split <;> rfl

def peak (k : Int) := bit (k=3 ∨ k=5)

theorem Centre.peak (h : 6≤b) : Centre b 1 peak := by
  constructor
  · intro k _ _
    unfold Across.peak bit
    split <;> omega
  refine ⟨fun k => bit (4≤k ∧ k≤5), by decide,?_,?_⟩
  · dsimp only [bit];split <;> omega
  intro k _ _
  dsimp only [Across.peak,bit]
  split <;> split <;> split <;> omega

theorem Centre.meter (c : Centre b p g) (lb : 5≤b) (hb : b≤r+1)
    (even : (r+1-b)%2=0) (lp : 0≤p) (hp : p≤1)
    (lu : 0≤u) (hu : u≤1) (lv : 0≤v) (hv : v≤1)
    (sum : (1+(r+1-b)/2)%2=(v-u)%2)
    (start : p=0 → u=0 → g 2=1)
    (last : b=r+1 → v=1 → 1≤g (r-(r-p)%2))
    (end' : b=r+1 → v=0 → g r≤1) :
    Meter r p u v (rate b p g) := by
  have top : rate b p g p=1 := by
    unfold rate mix beat bit
    rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
  refine ⟨lp,hp,lu,hu,lv,hv,?_,by omega,?_,?_,fun _ => top,?_,?_⟩
  · intro k _ _
    simp only [rate,mix,beat,bit]
    split
    · split
      · split <;> omega
      exact c.val k (by omega) (by omega)
    split <;> omega
  · intro e
    unfold rate mix
    split
    · rw [ite_eq_right (by omega)]
      exact last (by omega) e
    unfold beat bit
    split <;> omega
  · intro e
    unfold rate mix
    split
    · rw [ite_eq_right (by omega)]
      exact end' (by omega) e
    unfold beat bit
    split <;> omega
  · rintro rfl h
    have z : u=0 := by omega
    unfold rate mix
    rw [ite_eq_left (by omega),ite_eq_right (by omega),start rfl z]
  · have first : Count (rate b p g) 0 2 1 :=
      (beats 0 2 p lp hp (by decide)).same (by
        intro k _ _
        unfold rate mix;rw [ite_eq_left (by omega),ite_eq_left (by omega)]) rfl
    have second : Count (rate b p g) 2 b 0 := c.count.same (by
      intro k _ _
      unfold rate mix;rw [ite_eq_left (by omega),ite_eq_right (by omega)]) rfl
    have third : Count (rate b p g) b (r+1) ((r+1-b)/2) :=
      (beats b (r+1) p lp hp even).same (by
        intro k _ _
        unfold rate mix;rw [ite_eq_right (by omega)]) rfl
    exact ((first.cat second (by omega) (by omega)).cat third (by omega) hb).same
      (fun _ _ _ => rfl) (by omega)

end Across
end Thin.Fold
