module

public import Lemma040.Application
public import Lemma040.RPLow

@[expose] public section

namespace Heavy16.Certificate
open Finset Heavy
set_option autoImplicit false

/-- A match is on all ambient fours, even when some have zero weight. -/
def Matches (A : Family) (k : Kind) (f : Equiv.Perm Nat) : Prop :=
  Global.fixes f ∧ k ≠ .six1 ∧ k ≠ .six2 ∧
  Global.fam k.model ⊆ Global.send f (Global.fours A) ∧
  (k ≠ .eight → (Global.fours A).card = 7 ∧ Global.send f (Global.fours A) = Global.fam k.model)

def Classified (A : Family) : Prop := ∃ k f, Matches A k f

/-- One particular six-set and a certificate for its image. -/
def Covered (F : Family) : Prop :=
  ∃ (fs : List Nat) (pages : List (List Op)) (e : Equiv.Perm Nat),
    Global.fixes e ∧ Global.send e F = Global.fam fs ∧ Certified fs pages

variable {A F : Family} {w v : Weight} {x : ℝ}

/-- Debit exactly the positive fours outside the six. The price conclusion
on the padded family has already been restricted to the supplied support. -/
theorem impossible (h : Scaled A w v) (k : Top A v F x) :
    ¬ Global.Priced F (live A v) := by
  rintro ⟨a,d,ell,q⟩
  refine Price.low h k (p := a) (d := d) (ell := ell) ⟨q.top,?_,q.credit,q.strict⟩
  intro S hs
  exact q.large S (mem_filter.mp hs).1 (mem_filter.mp hs).2

theorem count_image (e : Equiv.Perm Nat) (B : Family) :
    (Global.fours (Global.send e B)).card = (Global.fours B).card := by
  rw [Global.permute_fours]
  exact card_image_of_injective _ (image_injective e.injective)

/-- Keep the entered six and the two families aligned. No weight is
assigned to an extra zero and no new choice is made at a tie. -/
theorem entered (h : Scaled A w v) (k : Top A v F x) (few : t A v ≤ 10)
    (many : 7 ≤ (Global.fours A).card) {fs : List Nat} {e : Equiv.Perm Nat}
    (fix : Global.fixes e) (image : Global.send e F = Global.fam fs) :
    Global.Ambient fs (Global.send e A) (Global.send e (live A v)) := by
  constructor
  · exact Global.send_mono e (filter_subset _ _)
  · intro T ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    exact Global.immobile e fix ▸ (image_mono (f := ⇑e) (h.sub S hs))
  · intro S hs T ht
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hs
    obtain ⟨C,hC,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi⟩ := h.meet B hB C hC
    obtain ⟨u,z⟩ := mem_inter.mp hi
    exact ⟨e i,mem_inter.mpr ⟨mem_image_of_mem e u,mem_image_of_mem e z⟩⟩
  · rw [count_image]
    exact few
  · rw [Global.permute_fours,← image]
    exact Global.send_mono e k.selected
  · rw [count_image]
    exact many

/-- The exit is present on this very tape. The initial relabeling is
followed by the exit relabeling, in that order, on the whole family. -/
theorem traced (h : Scaled A w v) (k : Top A v F x) (few : t A v ≤ 10)
    (many : 7 ≤ (Global.fours A).card) {fs : List Nat} {pages : List (List Op)}
    {e : Equiv.Perm Nat} (fix : Global.fixes e) (image : Global.send e F = Global.fam fs)
    (cert : Certified fs pages) :
    ∃ (kind : Kind) (g : Equiv.Perm Nat) (p : List Nat), Op.exit kind p ∈ pages.flatten ∧
      Global.fixes g ∧ Matches A kind (e.trans g) := by
  have c := entered h k few many fix image
  have answer := (Global.physical fs pages (Global.send e A) (Global.send e (live A v))
    cert c.sub c.points c.pair c.cap c.chosen c.many).2
  rcases answer with ⟨a,d,ell,pos,strict,top,large,credit⟩ | ⟨kind,g,⟨p,tag⟩,fg,n₁,n₂,sub,all⟩
  · exfalso
    apply impossible h k
    apply Global.pull_price e fix
    rw [image]
    exact ⟨a,d,ell,pos,strict,top,large,credit⟩
  · rw [count_image] at all
    rw [Global.permute_fours,Global.send_twice] at sub all
    refine ⟨kind,g,p,tag,fg,?_,n₁,n₂,sub,all⟩
    intro i hi
    rw [Equiv.trans_apply,fix i hi,fg i hi]

theorem classify (h : Scaled A w v) (k : Top A v F x) (few : t A v ≤ 10)
    (many : 7 ≤ (Global.fours A).card) (entry : Covered F) : Classified A := by
  obtain ⟨fs,pages,e,fix,image,cert⟩ := entry
  obtain ⟨kind,g,_,_,_,m⟩ := traced h k few many fix image cert
  exact ⟨kind,e.trans g,m⟩

end Heavy16.Certificate
