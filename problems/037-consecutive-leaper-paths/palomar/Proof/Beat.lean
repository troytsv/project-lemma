module

public import Proof.Weave

@[expose] public section

namespace Thin.Fold

/-- A two-state counter recording the parity of earlier free ends.
    Only a single incidence changes the state. -/
def Count (e : Int → Int) (l h w : Int) :=
  ∃ c : Int → Int, c l%2=0 ∧ c h%2=w%2 ∧
    ∀ k, l≤k → k<h → c (k+1)%2=(c k+e k)%2

structure Meter (r p u v : Int) (e : Int → Int) : Prop where
  low : 0≤p
  high : p≤1
  top : 0≤u
  top' : u≤1
  bot : 0≤v
  bot' : v≤1
  value : ∀ k, 0≤k → k≤r → 0≤e k ∧ e k≤2 ∧ (k%2≠p → e k=0)
  first : 1≤e p
  last : v=1 → 1≤e (r-(r-p)%2)
  tame : v=0 → e r≤1
  clear : u=1 → e p=1
  safe : p=0 → (u+e 0)%2=1 → e 2=1
  flow : Count e 0 (r+1) (v-u)

structure Params (r t a : Int) : Prop where
  tall : 6≤r
  positive : 1≤t
  narrow : t≤r-2
  low : 0≤a
  high : a≤1
  third : t=r-2 → a=0

/-- e is the supply at the boundary touching strand 0, f at the far strand. -/
structure Score (r t a u v : Int) (e f : Int → Int) : Prop where
  whole : Patch (region 0 (r+1) t ((a+1-t)%2)) (tips t e f)
  left : Meter r a u v e
  right : Meter r ((a+1-t)%2) ((u+1-t)%2) ((v+1-t)%2) f
  first : a=0 → t<r-2 → u=1
  second : a=1 → v=r%2
  third : t=r-2 → u=0 ∧ v=(r+1)%2
  fourth : t=r-3 → r%2=0 → u=1
  bare : t=r-2 → r%2=0 → ∀ k, 2≤k → k≤r → f k=0

def Equipped (r t a : Int) := ∃ u v e f, Score r t a u v e f

variable {e f : Int → Int} {l b h x y : Int}

theorem Count.same (s : Count e l h x) (eq : ∀ k, l≤k → k<h → (e k)%2=(f k)%2)
    (d : x%2=y%2) : Count f l h y := by
  obtain ⟨c,i,j,a⟩ := s
  refine ⟨c,i,j.trans d,?_⟩
  intro k lo hi
  have := eq k lo hi
  have := a k lo hi
  omega

theorem Count.cat (s : Count e l b x) (t : Count e b h y) (lb : l≤b) (bh : b≤h) :
    Count e l h (x+y) := by
  obtain ⟨c,i,j,a⟩ := s
  obtain ⟨d,k,n,g⟩ := t
  let f := fun z => if z<b then c z else d z+x
  have f₁ (z : Int) (hz : z≤b) : f z%2=c z%2 := by
    unfold f
    split
    · rfl
    have ez : z=b := by omega
    rw [ez]; omega
  have f₂ (z : Int) (hz : b≤z) : f z=d z+x := by
    exact ite_eq_right (by omega)
  refine ⟨f,(f₁ l lb).trans i,by rw [f₂ h bh]; omega,?_⟩
  intro z lo hi
  by_cases g' : z<b
  · have := a z lo g'
    have := f₁ z (by omega)
    rw [f₁ (z+1) (by omega)]; omega
  have := g z (by omega) hi
  rw [f₂ _ (by omega),f₂ _ (by omega)]; omega

def beat (p k : Int) := bit (k%2=p)

theorem beats (l h p : Int) (low : 0≤p) (high : p≤1) (even : (h-l)%2=0) :
    Count (beat p) l h ((h-l)/2) := by
  refine ⟨fun k => (k+1-p)/2-(l+1-p)/2, by dsimp only;omega, by dsimp only;omega,?_⟩
  intro k _ _
  dsimp only [beat,bit]
  split <;> omega

theorem Meter.clock {r p u v : Int} (M : Meter r p u v e) :
    ∃ c : Int → Int, c 0=u ∧ c (r+1)=v ∧ (∀ i, 0≤c i ∧ c i≤1) ∧
      ∀ i, 0≤i → i≤r → c (i+1)=(c i+e i)%2 := by
  obtain ⟨c,b,d,g⟩ := M.flow
  have := M.top
  have := M.top'
  have := M.bot
  have := M.bot'
  refine ⟨fun k => (c k+u)%2,by dsimp only;omega,by dsimp only;omega,fun _ => by dsimp only;omega,?_⟩
  intro i lo hi
  dsimp only
  have := g i lo (by omega)
  omega

end Thin.Fold
