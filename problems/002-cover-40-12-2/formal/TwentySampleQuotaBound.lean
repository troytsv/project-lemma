import TwentySampleFastTest

namespace CoverForty.TwentySample
open Finset GradedPrice

/-- Each completion row meeting an existing axis at least twice spends one unit
of its remaining eight-unit excess budget. The base counts physical copies. -/
theorem dirty_card_le_room {base : List Nat} {F : Finset Nat}
    (fits : ColorTree.Fits rowTest base F) {a : Nat} (ha : a ∈ base) :
    (F.filter (fun m => 1 < fastRank (a &&& m))).card ≤ 8 - fastCharge base a := by
  classical
  have pass := fits F.toList F.nodup_toList (fun _ h => mem_toList.mp h)
  have member : a ∈ F.toList ++ base := List.mem_append_right _ ha
  have pref := (Bool.and_eq_true_iff.mp pass).1
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pref).1 a member
  have charge : numericCharge (F.toList ++ base) a ≤ 8 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
  rw [numericCharge,List.map_append,List.sum_append,sum_map_toList] at charge
  let D := F.filter (fun m => 1 < fastRank (a &&& m))
  have spend : D.card ≤ ∑ m ∈ D, maskExtra a m := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
      (sum_le_sum (s := D) (f := fun _ => (1 : Nat)) (g := maskExtra a)
        (fun m hm => by
          have paid := (mem_filter.mp hm).2
          unfold maskExtra
          rw [← fastRank_eq]
          omega))
  have all := spend.trans (sum_le_sum_of_subset (f := maskExtra a) (filter_subset ..))
  change D.card ≤ F.sum (maskExtra a) at all
  change D.card ≤ _
  have fixed : fastCharge base a = (base.map (maskExtra a)).sum := by
    simp only [fastCharge,fastRank_eq]
    rfl
  rw [fixed]
  omega

#print axioms dirty_card_le_room
end CoverForty.TwentySample
