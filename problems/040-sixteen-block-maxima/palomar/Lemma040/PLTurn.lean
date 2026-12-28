module

public import Lemma040.PLCells

@[expose] public section

namespace Prefix16
open Heavy16 Finset Cov
set_option autoImplicit false
set_option maxHeartbeats 950000

def fixes (e : Equiv.Perm Nat) : Prop := ∀ i, 16 ≤ i → e i = i
def send (e : Equiv.Perm Nat) (F : Family) : Family := F.image (fun S => S.image e)

theorem permutes {e : Equiv.Perm Nat} (h : fixes e) {i : Nat} (hi : i < 16) :
    e i < 16 := by
  by_contra high
  have eq : e i = i := e.injective (h _ (Nat.le_of_not_lt high))
  rw [eq] at high
  exact high hi

theorem inside {e : Equiv.Perm Nat} (h : fixes e) (i : Nat) (hi : i ∈ range 16) :
    e i ∈ range 16 := mem_range.mpr (permutes h (mem_range.mp hi))


theorem fixed_symm {e : Equiv.Perm Nat} (h : fixes e) : fixes e.symm := by
  intro i hi
  exact e.symm_apply_eq.mpr (h i hi).symm

theorem after {e f : Equiv.Perm Nat} (he : fixes e) (hf : fixes f) :
    fixes (e.trans f) := fun i hi => by rw [Equiv.trans_apply,he i hi,hf i hi]

theorem send_twice (e f : Equiv.Perm Nat) (F : Family) :
    send (e.trans f) F = send f (send e F) := by
  simp only [send,image_image,Function.comp_def]
  rfl

/-- Extend the actual label function on the sixteen inputs by the identity.
    The raw function need not be injective away from the board. -/
theorem extend {u : Nat → Nat} (b : Transport.Bij u) :
    ∃ e : Equiv.Perm Nat, fixes e ∧ ∀ i < 16, e i = u i := by
  let f : Nat → Nat := fun i => if i < 16 then u i else i
  have lo (i : Nat) (hi : i < 16) : f i = u i := by simp [f,hi]
  have hi (i : Nat) (h : ¬ i < 16) : f i = i := by simp [f,h]
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      by_cases a : i < 16
      · by_cases c : j < 16
        · rw [lo i a,lo j c] at eq
          exact b.inj i j a c eq
        · rw [lo i a,hi j c] at eq
          exact (c (eq ▸ b.bound i a)).elim
      · by_cases c : j < 16
        · rw [hi i a,lo j c] at eq
          exact (a (eq.symm ▸ b.bound j c)).elim
        · rw [hi i a,hi j c] at eq
          exact eq
    · intro j
      by_cases a : j < 16
      · obtain ⟨i,h,eq⟩ := b.sur j a
        exact ⟨i,(lo i h).trans eq⟩
      · exact ⟨j,hi j a⟩
  exact ⟨Equiv.ofBijective f bij,fun i h => hi i (Nat.not_lt.mpr h),lo⟩

theorem bits {e : Equiv.Perm Nat} (h : fixes e) {a b : Nat}
    (matchBits : ∀ i < 16, a.testBit i = b.testBit (e i)) :
    (cells a).image e = cells b := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨low,bit⟩ := mem_cells.mp hi
    exact mem_cells.mpr ⟨permutes h low,(matchBits i low).symm.trans bit⟩
  · intro hj
    obtain ⟨low,bit⟩ := mem_cells.mp hj
    have l := permutes (fixed_symm h) low
    refine mem_image.mpr ⟨e.symm j,mem_cells.mpr ⟨l,?_⟩,e.apply_symm_apply j⟩
    rw [matchBits _ l,e.apply_symm_apply]
    exact bit

/-- Renamed determines an image of sets only. In particular it cannot
    supply the distinctness of the list of target rows. -/
theorem turn {A B : List Nat} (h : Renamed A B) :
    ∃ e : Equiv.Perm Nat, fixes e ∧ send e (fam A) = fam B := by
  obtain ⟨u,b,i,s,fwd,rev⟩ := h
  obtain ⟨e,f,agree⟩ := extend (u := u) ⟨b,i,s⟩
  have transfer (x y : Nat) (m : ∀ j < 16, x.testBit j = y.testBit (u j)) :
      (cells x).image e = cells y :=
    bits f (fun j hj => by rw [agree j hj,m j hj])
  refine ⟨e,f,?_⟩
  ext T
  constructor
  · intro ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨a,ha,rfl⟩ := member.mp hs
    obtain ⟨b,hb,ok⟩ := fwd a ha
    exact member.mpr ⟨b,hb,(transfer a b ok).symm⟩
  · intro ht
    obtain ⟨b,hb,rfl⟩ := member.mp ht
    obtain ⟨a,ha,ok⟩ := rev b hb
    exact mem_image.mpr ⟨cells a, member.mpr ⟨a,ha,rfl⟩,transfer a b ok⟩

end Prefix16
