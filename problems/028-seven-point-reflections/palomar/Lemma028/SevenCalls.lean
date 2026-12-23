module

public import Lemma028.SevenDemand

@[expose] public section

namespace Route7
open Seven Finset Reflection019

def push {α β : Type} (f : α → β) (c : Call α) : Call β :=
  (f c.1,f c.2.1,f c.2.2.1,c.2.2.2.map f)
theorem calls_map {α β : Type} (f : α → β) (L : List α) :
    calls (L.map f) = (calls L).map (push f) := by
  rcases L with _|⟨_,_|⟨_,_⟩⟩ <;> simp [calls,List.map_map,Function.comp_def,push]

def Covered (L : List ℤ) : Prop :=
  ∀ c ∈ calls L, ∃ a ∈ c.2.1 :: c.2.2.2, ∃ b ∈ c.2.2.2,
    2*c.1-c.2.2.1=2*a-b

theorem Covered.image {L : List ℤ} (h : Covered L) (d : ℤ) :
    Covered (L.map (affine 0 d)) := by
  intro c hc
  rw [calls_map] at hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  obtain ⟨a,ha,b,hb,he⟩ := h _ hw
  refine ⟨affine 0 d a,?_,affine 0 d b,List.mem_map_of_mem hb,?_⟩
  · exact List.mem_map_of_mem (f:=affine 0 d) ha
  · simp only [push,affine_reflection,he]

theorem two_forces {T : Chart} {t : ℤ} {p : V} (hc : Covered (T.map (ev t p)))
    {c : Call V} (hc' : c ∈ calls T) :
    ∃ r ∈ hitRows c, dot p r=0 := by
  have hm : push (ev t p) c ∈ calls (T.map (ev t p)) := by
    rw [calls_map]
    exact List.mem_map_of_mem hc'
  obtain ⟨a,ha,b,hb,he⟩ := hc _ hm
  change a ∈ (c.2.1::c.2.2.2).map (ev t p) at ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  refine ⟨_,List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,?_⟩
  change 2*ev t p c.1 - ev t p c.2.2.1 = 2*ev t p x - ev t p y at he
  unfold ev at he
  simp only [refl,dot_minus,dot_times]
  linear_combination he

/-- Mode zero has no extra requirement. Mode one means a target budget.
Larger modes select an outgoing value that has to survive. -/
def need (mode : ℕ) (L : List ℤ) : Prop :=
  if mode=0 then True else if mode=1 then Pressure L.toFinset else Covered L

abbrev Node := Chart × ℕ
def Safe (S : Node) : Prop := ∀ t p, Bad (labels S.1 t p) → need S.2 (S.1.map (ev t p)) → False

theorem kill {T : Chart} {t : ℤ} {p : V} {i : ℕ}
    (bad : Bad (labels T t p)) (req : need (i+1) (T.map (ev t p)))
    (ok : gate T i = true) : ∃ r ∈ rankRows T i, r ≠ O ∧ dot p r=0 := by
  cases i with
  | zero =>
    exact pressure_rows bad.ap (by simpa [need,labels] using req) (of_decide_eq_true ok)
  | succ i =>
    have hh : Covered (T.map (ev t p)) := by simpa [need] using req
    cases c : (calls T)[i]? with
    | none => simp [gate,c] at ok
    | some f =>
      obtain ⟨r,hr,he⟩ := two_forces hh (List.mem_of_getElem? c)
      simp [gate,c] at ok
      rw [rankRows,c]
      exact ⟨r,hr,fun e => ok (e ▸ hr),he⟩

end Route7
