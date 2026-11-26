import PencilWordDistances

namespace CoverForty.PencilRows
open Finset

abbrev Endpoint := Fin 4 × Fin 3

def pairCovers (W : Finset Word) (exact : Bool) : Finset (Finset Endpoint) :=
  (univ.powersetCard 2).filter fun P => ∀ w ∈ W,
    if exact then (P.filter (fun p => w p.1 = p.2)).card = 1 else ∃ p ∈ P, w p.1 = p.2

private def agreement (w v : Word) : Nat :=
  (List.finRange 4).countP fun j => w j == v j

private theorem agreement_card (w v : Word) :
    agreement w v = (univ.filter fun j => w j = v j).card := by
  unfold agreement
  have h := (List.nodup_finRange 4).filter (fun j => w j == v j)
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup h]
  congr 1
  ext j
  simp

private def zeroWord : Word := fun _ => 0

private def adjacent (w v : Word) : Bool :=
  let n := agreement w v
  n == 1 || n == 2

private def costly (w : Word) : Bool := agreement zeroWord w == 2

private def words : List Word :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b =>
    (List.finRange 3).flatMap fun c => (List.finRange 3).map fun d => ![a,b,c,d]

private theorem mem_words (w : Word) : w ∈ words := by
  apply List.mem_flatMap.mpr
  refine ⟨w 0,List.mem_finRange _,List.mem_flatMap.mpr ⟨w 1,List.mem_finRange _,?_⟩⟩
  refine List.mem_flatMap.mpr ⟨w 2,List.mem_finRange _,List.mem_map.mpr ⟨w 3,List.mem_finRange _,?_⟩⟩
  funext j
  fin_cases j <;> rfl

private def endpoints : List Endpoint :=
  (List.finRange 4).flatMap fun i => (List.finRange 3).map fun a => (i,a)

private theorem mem_endpoints (p : Endpoint) : p ∈ endpoints :=
  List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

private def code (p : Endpoint) : Nat := 3 * p.1.val + p.2.val

private theorem code_injective : Function.Injective code := by decide +kernel

private def endpointPairs : List (Endpoint × Endpoint) :=
  endpoints.flatMap fun p => (endpoints.filter fun q => code p < code q).map fun q => (p,q)

private theorem mem_endpointPairs {p q : Endpoint} (h : code p < code q) :
    (p,q) ∈ endpointPairs :=
  List.mem_flatMap.mpr ⟨p,mem_endpoints p,List.mem_map.mpr
    ⟨q,List.mem_filter.mpr ⟨mem_endpoints q,by simpa using h⟩,rfl⟩⟩

private def accepts (exact : Bool) (w : Word) (P : Endpoint × Endpoint) : Bool :=
  let a := w P.1.1 == P.1.2
  let b := w P.2.1 == P.2.2
  if exact then xor a b else a || b

private theorem accepts_of_cover {exact : Bool} {W : Finset Word} {w : Word} (hw : w ∈ W)
    {p q : Endpoint} (ne : p ≠ q) (h : ({p,q} : Finset Endpoint) ∈ pairCovers W exact) :
    accepts exact w (p,q) = true := by
  have hits := (mem_filter.mp h).2 w hw
  cases exact <;> by_cases hp : w p.1 = p.2 <;> by_cases hq : w q.1 = q.2 <;>
    simp_all [accepts,filter_insert,filter_singleton]

private def check (exact : Bool) (maxPairs : Nat) :
    Nat → Nat → Nat → List Word → List (Endpoint × Endpoint) → Bool
  | _, 0, _, _, pairs => (pairs.length ≤ maxPairs) && pairs.all (fun (p,q) => p.1 == q.1)
  | 0, _ + 1, _, _, _ => true
  | _ + 1, _ + 1, _, [], _ => true
  | fuel + 1, n + 1, room, w :: ws, pairs =>
    if ws.length + 1 < n + 1 then true else
      ((costly w && room == 0) ||
        check exact maxPairs fuel n (room - if costly w then 1 else 0)
          (ws.filter (adjacent w)) (pairs.filter (accepts exact w))) &&
        check exact maxPairs fuel (n + 1) room ws pairs

private theorem check_sound {exact : Bool} {maxPairs fuel n room : Nat} {pool : List Word}
    {pairs : List (Endpoint × Endpoint)} {T : Finset Word} (size : T.card = n)
    (fuelOK : pool.length ≤ fuel) (inside : ∀ w ∈ T, w ∈ pool)
    (pair : ∀ w ∈ T, ∀ v ∈ T, w ≠ v → adjacent w v = true)
    (mark : (T.filter fun w => costly w).card ≤ room)
    (ok : check exact maxPairs fuel n room pool pairs = true) :
    ∃ surviving : List (Endpoint × Endpoint), surviving.length ≤ maxPairs ∧
      (∀ p ∈ surviving, p.1.1 = p.2.1) ∧
      (∀ p ∈ pairs, (∀ w ∈ T, accepts exact w p = true) → p ∈ surviving) := by
  classical
  induction fuel generalizing n room pool pairs T with
  | zero =>
    have nil : pool = [] := List.length_eq_zero_iff.mp (by omega)
    have empty : T = ∅ := eq_empty_iff_forall_notMem.mpr (by simpa [nil] using inside)
    have : n = 0 := by simpa [empty] using size.symm
    simp [this,check] at ok
    exact ⟨pairs,ok.1,by simpa using ok.2,fun _ hp _ => hp⟩
  | succ fuel ih =>
    cases n with
    | zero =>
      simp [check] at ok
      exact ⟨pairs,ok.1,by simpa using ok.2,fun _ hp _ => hp⟩
    | succ n =>
      cases pool with
      | nil =>
        have empty : T = ∅ := eq_empty_iff_forall_notMem.mpr (by simpa using inside)
        simp [empty] at size
      | cons w ws =>
        have wsOK : ws.length ≤ fuel := by simpa using fuelOK
        have cardBound : T.card ≤ (w :: ws).length :=
          (card_le_card (show T ⊆ (w :: ws).toFinset from fun v hv => List.mem_toFinset.mpr (inside v hv))).trans
            (List.toFinset_card_le _)
        have enough : ¬ws.length + 1 < n + 1 := by simp at cardBound; omega
        simp only [check,enough,ite_false,Bool.and_eq_true,Bool.or_eq_true] at ok
        by_cases hw : w ∈ T
        · have cardErase : (T.erase w).card = n := by rw [card_erase_of_mem hw,size]; omega
          have filterErase : (T.erase w).filter (fun v => costly v) =
              (T.filter fun v => costly v).erase w := by ext v; simp [and_assoc]
          have passed : ¬ (costly w = true ∧ (room == 0) = true) := by
            rintro ⟨cost,eq⟩
            have pos : 0 < (T.filter fun v => costly v).card :=
              card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,cost⟩⟩
            have zero : room = 0 := by simpa using eq
            omega
          have budget : ((T.erase w).filter fun v => costly v).card ≤
              room - (if costly w then 1 else 0) := by
            rw [filterErase]
            by_cases cost : costly w = true
            · simp only [cost,ite_true]
              rw [card_erase_of_mem (mem_filter.mpr ⟨hw,cost⟩)]
              omega
            · have miss : w ∉ T.filter (fun v => costly v) := fun h => cost (mem_filter.mp h).2
              simpa [cost,erase_eq_of_notMem miss] using mark
          obtain ⟨surviving,bound,ray,sub⟩ := ih cardErase
            ((List.length_filter_le ..).trans wsOK)
            (fun v hv => by
              obtain ⟨ne,hv⟩ := mem_erase.mp hv
              exact List.mem_filter.mpr ⟨(List.mem_cons.mp (inside v hv)).resolve_left ne,
                pair w hw v hv ne.symm⟩)
            (fun a ha b hb ne => pair a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne)
            budget (ok.1.resolve_left passed)
          exact ⟨surviving,bound,ray,fun p hp covers =>
            sub p (List.mem_filter.mpr ⟨hp,covers w hw⟩) (fun v hv => covers v (mem_of_mem_erase hv))⟩
        · exact ih size wsOK
            (fun v hv => (List.mem_cons.mp (inside v hv)).resolve_left (fun e => hw (e ▸ hv)))
            pair mark ok.2

private def initialWords := words.filter (adjacent zeroWord)

private def initialPairs (exact : Bool) := endpointPairs.filter (accepts exact zeroWord)

private def census (exact : Bool) (n maxPairs : Nat) : Bool :=
  check exact maxPairs initialWords.length n 2 initialWords (initialPairs exact)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem census_seven : census true 6 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem census_eight : census false 7 1 = true := by decide +kernel

private theorem census_sound (exact : Bool) (n maxPairs : Nat) (ok : census exact n maxPairs = true)
    (W : Finset Word) (size : W.card = n + 1)
    (root : zeroWord ∈ W)
    (dist : ∀ w ∈ W, ∀ v ∈ W, w ≠ v →
      (univ.filter fun j => w j = v j).card = 1 ∨ (univ.filter fun j => w j = v j).card = 2)
    (mark : (W.filter (fun w => (univ.filter fun j => zeroWord j = w j).card = 2)).card ≤ 2) :
    (pairCovers W exact).card ≤ maxPairs ∧
      ∀ P ∈ pairCovers W exact, ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 := by
  classical
  let T := W.erase zeroWord
  have Tsize : T.card = n := by simp [T,card_erase_of_mem root,size]
  have adj (w v : Word) (hw : w ∈ W) (hv : v ∈ W) (ne : w ≠ v) : adjacent w v = true := by
    simpa [adjacent,agreement_card] using dist w hw v hv ne
  have budget : (T.filter fun w => costly w).card ≤ 2 := by
    apply (card_le_card ?_).trans mark
    intro w hw
    obtain ⟨h,cost⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_of_mem_erase h,by simpa [costly,agreement_card] using cost⟩
  obtain ⟨surv,bound,ray,good⟩ := check_sound Tsize le_rfl
    (fun w hw => List.mem_filter.mpr ⟨mem_words w,
      adj zeroWord w root (mem_of_mem_erase hw) (mem_erase.mp hw).1.symm⟩)
    (fun w hw v hv ne => adj w v (mem_of_mem_erase hw) (mem_of_mem_erase hv) ne)
    budget ok
  have represent (P : Finset Endpoint) (hP : P ∈ pairCovers W exact) :
      ∃ p q, P = {p,q} ∧ (p,q) ∈ surv := by
    have two := (mem_powersetCard.mp (mem_filter.mp hP).1).2
    obtain ⟨a,b,ne,ab⟩ := card_eq_two.mp two
    have sorted : ∃ p q, code p < code q ∧ P = {p,q} := by
      rcases lt_or_gt_of_ne (fun e => ne (code_injective e)) with lt | gt
      · exact ⟨a,b,lt,ab⟩
      · exact ⟨b,a,gt,ab.trans (by ext x; simp [or_comm])⟩
    obtain ⟨p,q,lt,rfl⟩ := sorted
    have pneq : p ≠ q := fun e => (lt_irrefl _) (e ▸ lt)
    refine ⟨p,q,rfl,good (p,q) ?_ ?_⟩
    · exact List.mem_filter.mpr ⟨mem_endpointPairs lt,accepts_of_cover root pneq hP⟩
    · exact fun w hw => accepts_of_cover (mem_of_mem_erase hw) pneq hP
  let asSet (p : Endpoint × Endpoint) : Finset Endpoint := {p.1,p.2}
  constructor
  · have sub : pairCovers W exact ⊆ surv.toFinset.image asSet := by
      intro P hP
      obtain ⟨p,q,rfl,h⟩ := represent P hP
      exact mem_image.mpr ⟨(p,q),List.mem_toFinset.mpr h,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans ((List.toFinset_card_le _).trans bound))
  · intro P hP p hp q hq
    obtain ⟨a,b,rfl,h⟩ := represent P hP
    have eq := ray (a,b) h
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all

theorem seven_exact_pair_census (W : Finset Word) (size : W.card = 7)
    (root : (fun _ => 0) ∈ W)
    (dist : ∀ w ∈ W, ∀ v ∈ W, w ≠ v →
      (univ.filter fun j => w j = v j).card = 1 ∨ (univ.filter fun j => w j = v j).card = 2)
    (mark : (W.filter (fun w => (univ.filter fun j => (0 : Fin 3) = w j).card = 2)).card ≤ 2) :
    (pairCovers W true).card ≤ 2 ∧
      ∀ P ∈ pairCovers W true, ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 :=
  census_sound true 6 2 census_seven W size root dist mark

theorem eight_hit_pair_census (W : Finset Word) (size : W.card = 8)
    (root : (fun _ => 0) ∈ W)
    (dist : ∀ w ∈ W, ∀ v ∈ W, w ≠ v →
      (univ.filter fun j => w j = v j).card = 1 ∨ (univ.filter fun j => w j = v j).card = 2)
    (mark : (W.filter (fun w => (univ.filter fun j => (0 : Fin 3) = w j).card = 2)).card ≤ 2) :
    (pairCovers W false).card ≤ 1 ∧
      ∀ P ∈ pairCovers W false, ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 :=
  census_sound false 7 1 census_eight W size root dist mark

end CoverForty.PencilRows
