import FloorBound

namespace CheckTail
open Physical
open Interval (Loss Play cut duo off Region allPts D)

theorem agree {a c : Nat} (h : Region a c) (P : Nat → Prop) (x) :
    take a c P x = cut a c P x := by
  funext z; apply propext
  apply and_congr_right; intro _
  rw [←monoid h.2.1,Interval.member h]
  unfold D; omega

theorem transfer {a c : Nat} (h : Region a c) (P : Nat → Prop) :
    Lost a c P ↔ Loss a c off P := by
  constructor
  · intro l
    induction l with
    | @play P reply legal _ ih =>
      refine Play.all (fun t => t) ?_
      intro x p
      have d := legal x p
      have q := ih x p
      rw [agree h] at d q
      rw [agree h] at q
      exact .pick d q
  have go : ∀ t Q, Play a c off t Q →
      (t=false → Lost a c Q) ∧ (t=true → ∃ y, Q y ∧ Lost a c (cut a c Q y)) := by
    intro t Q v
    induction v with
    | exit e => exact False.elim e
    | @pick Q x e _ ih => exact ⟨by intro h; contradiction,fun _ => ⟨x,e,ih.1 rfl⟩⟩
    | @all Q _ _ ih =>
      have f (x) (q : Q x) : ∃ y, take a c Q x y ∧ Lost a c (take a c (take a c Q x) y) := by
        obtain ⟨y,k,g⟩ := (ih x q).2 rfl
        rw [agree h]; exact ⟨y,k,by rw [agree h]; exact g⟩
      exact ⟨fun _ => .play (fun x p => Classical.choose (f x p))
        (fun x p => (Classical.choose_spec (f x p)).1)
        (fun x p => (Classical.choose_spec (f x p)).2),by intro h; contradiction⟩
  exact fun q => (go false P q).1 rfl

theorem raw : ∀ a c : Nat, 7≤c → 3*(c-1)≤a → a%2=0 → c%2=1 →
    Lost a c (fun _ => True) ∧
    ∀ P : Nat → Prop, (∀ x, x<2*a+c-4 → P x) →
      (∀ y, P y → ∀ x, x≤y → Sum a c (y-x) → P x) →
      ∀ x, x<2*a+c-4 → ∃ y, take a c P x y ∧ Lost a c (take a c (take a c P x) y) := by
  intro a c d h oa oc
  have r : Region a c := by unfold Region; omega
  refine ⟨(transfer r _).mpr (Layers.entire a c d h oa oc),?_⟩
  intro P l b x k
  have z : Interval.Front a c allPts (2*a+c-4) P := by
    refine ⟨fun _ _ => trivial,fun _ g _ => l _ g,?_⟩
    intro t p i _ v
    unfold D at v
    apply b t p i (by omega)
    rw [←monoid r.2.1,Interval.member r]; omega
  have f := Layers.consecutive a c d h oa oc P z x k
  have q := (Interval.total (Interval.cutBound a c x P) (J:=off)).resolve_right
    (fun u => f ⟨l _ k,u⟩)
  cases q with
  | exit w => exact False.elim w
  | @pick _ y e w =>
    rw [agree r]
    exact ⟨y,e,by rw [agree r]; exact (transfer r _).mpr w⟩

#print axioms transfer
#print axioms raw
end CheckTail
