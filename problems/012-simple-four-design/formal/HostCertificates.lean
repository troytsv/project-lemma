import CyclicFamily
namespace Design13.HostParity
open Cyclic TripleDeck
def canon (b : Nat) := (orbit b).foldl min b
structure Certificate where
  hosts : List Nat
  tests : List Nat
def isHost (c : Certificate) (b : Nat) := c.hosts.contains (canon b)
def tests (c : Certificate) := developed c.tests
def degree (ts : List Nat) (b : Nat) := ts.countP (fun q => q &&& b == q)
def tableII : Certificate := ⟨[63, 95, 119, 175, 219, 221, 235, 237, 243, 245, 311, 317, 335, 347, 359, 363, 371, 377, 399, 407, 411, 413, 427, 429, 437, 455, 485, 497, 571, 573, 591, 605, 615, 627, 629, 663, 667, 679, 683, 697, 717, 723, 729, 741, 745, 797, 811, 813, 819, 839, 853, 857, 869, 873, 915, 969, 1175, 1181, 1191, 1203, 1205, 1235, 1323, 1333, 1357, 1365], [15, 23, 89, 135, 139, 153, 165, 195, 197, 201, 269, 277, 281, 291, 297, 325, 393]⟩
def tableIII : Certificate := ⟨[111, 123, 125, 159, 183, 187, 189, 207, 215, 231, 249, 287, 303, 315, 343, 349, 365, 373, 423, 435, 441, 459, 461, 467, 469, 473, 483, 489, 559, 567, 599, 603, 619, 621, 633, 655, 669, 685, 691, 693, 711, 715, 725, 739, 795, 807, 821, 825, 843, 845, 851, 917, 921, 933, 937, 1179, 1195, 1197, 1227, 1229, 1237, 1253, 1325, 1331, 1355, 1363], [23, 27, 43, 53, 75, 77, 105, 149, 169, 195, 197, 201, 209, 225, 269, 277, 291, 305, 393, 549, 553]⟩

def sound (c : Certificate) : Bool :=
  ((tests c).all (fun q => (subsets 13 4).contains q)) &&
  ((subsets 13 6).all (fun b => degree (tests c) b % 2 == (isHost c b).toNat)) &&
  ((representatives 6).all (fun b => (orbit b).all (fun x => isHost c x == isHost c b)))

set_option maxRecDepth 150000
set_option maxHeartbeats 35000000


private def input (c : Certificate) : Nat → List Nat
  | 0 => tests c
  | 1 => subsets 13 6
  | _ => representatives 6

private def property (c : Certificate) : Nat → Nat → Bool
  | 0, q => (subsets 13 4).contains q
  | 1, b => degree (tests c) b % 2 == (isHost c b).toNat
  | _, b => (orbit b).all (fun x => isHost c x == isHost c b)

private def piece (c : Certificate) (p start size : Nat) :=
  (((input c p).drop start).take size).all (property c p)

private def tailCheck (c : Certificate) (p start : Nat) :=
  ((input c p).drop start).all (property c p)

private theorem stitch (c : Certificate) (p start size : Nat)
    (front : piece c p start size = true)
    (back : tailCheck c p (start + size) = true) : tailCheck c p start = true := by
  unfold piece at front
  unfold tailCheck at *
  have h := congrArg (fun xs : List Nat => xs.all (property c p))
    (List.take_append_drop size ((input c p).drop start))
  change (((input c p).drop start).take size ++ ((input c p).drop start).drop size).all
    (property c p) = ((input c p).drop start).all (property c p) at h
  rw [List.all_append, front, List.drop_drop, back] at h
  exact h.symm

private theorem first0p0 : piece tableII 0 0 64 = true := by decide +kernel
private theorem first0p64 : piece tableII 0 64 64 = true := by decide +kernel
private theorem first0p128 : piece tableII 0 128 64 = true := by decide +kernel
private theorem first0p192 : piece tableII 0 192 64 = true := by decide +kernel
private theorem first0 : tailCheck tableII 0 0 = true := by
  apply stitch tableII 0 0 64 first0p0
  apply stitch tableII 0 64 64 first0p64
  apply stitch tableII 0 128 64 first0p128
  apply stitch tableII 0 192 64 first0p192
  decide +kernel

private theorem first1p0 : piece tableII 1 0 64 = true := by decide +kernel
private theorem first1p64 : piece tableII 1 64 64 = true := by decide +kernel
private theorem first1p128 : piece tableII 1 128 64 = true := by decide +kernel
private theorem first1p192 : piece tableII 1 192 64 = true := by decide +kernel
private theorem first1p256 : piece tableII 1 256 64 = true := by decide +kernel
private theorem first1p320 : piece tableII 1 320 64 = true := by decide +kernel
private theorem first1p384 : piece tableII 1 384 64 = true := by decide +kernel
private theorem first1p448 : piece tableII 1 448 64 = true := by decide +kernel
private theorem first1p512 : piece tableII 1 512 64 = true := by decide +kernel
private theorem first1p576 : piece tableII 1 576 64 = true := by decide +kernel
private theorem first1p640 : piece tableII 1 640 64 = true := by decide +kernel
private theorem first1p704 : piece tableII 1 704 64 = true := by decide +kernel
private theorem first1p768 : piece tableII 1 768 64 = true := by decide +kernel
private theorem first1p832 : piece tableII 1 832 64 = true := by decide +kernel
private theorem first1p896 : piece tableII 1 896 64 = true := by decide +kernel
private theorem first1p960 : piece tableII 1 960 64 = true := by decide +kernel
private theorem first1p1024 : piece tableII 1 1024 64 = true := by decide +kernel
private theorem first1p1088 : piece tableII 1 1088 64 = true := by decide +kernel
private theorem first1p1152 : piece tableII 1 1152 64 = true := by decide +kernel
private theorem first1p1216 : piece tableII 1 1216 64 = true := by decide +kernel
private theorem first1p1280 : piece tableII 1 1280 64 = true := by decide +kernel
private theorem first1p1344 : piece tableII 1 1344 64 = true := by decide +kernel
private theorem first1p1408 : piece tableII 1 1408 64 = true := by decide +kernel
private theorem first1p1472 : piece tableII 1 1472 64 = true := by decide +kernel
private theorem first1p1536 : piece tableII 1 1536 64 = true := by decide +kernel
private theorem first1p1600 : piece tableII 1 1600 64 = true := by decide +kernel
private theorem first1p1664 : piece tableII 1 1664 64 = true := by decide +kernel
private theorem first1 : tailCheck tableII 1 0 = true := by
  apply stitch tableII 1 0 64 first1p0
  apply stitch tableII 1 64 64 first1p64
  apply stitch tableII 1 128 64 first1p128
  apply stitch tableII 1 192 64 first1p192
  apply stitch tableII 1 256 64 first1p256
  apply stitch tableII 1 320 64 first1p320
  apply stitch tableII 1 384 64 first1p384
  apply stitch tableII 1 448 64 first1p448
  apply stitch tableII 1 512 64 first1p512
  apply stitch tableII 1 576 64 first1p576
  apply stitch tableII 1 640 64 first1p640
  apply stitch tableII 1 704 64 first1p704
  apply stitch tableII 1 768 64 first1p768
  apply stitch tableII 1 832 64 first1p832
  apply stitch tableII 1 896 64 first1p896
  apply stitch tableII 1 960 64 first1p960
  apply stitch tableII 1 1024 64 first1p1024
  apply stitch tableII 1 1088 64 first1p1088
  apply stitch tableII 1 1152 64 first1p1152
  apply stitch tableII 1 1216 64 first1p1216
  apply stitch tableII 1 1280 64 first1p1280
  apply stitch tableII 1 1344 64 first1p1344
  apply stitch tableII 1 1408 64 first1p1408
  apply stitch tableII 1 1472 64 first1p1472
  apply stitch tableII 1 1536 64 first1p1536
  apply stitch tableII 1 1600 64 first1p1600
  apply stitch tableII 1 1664 64 first1p1664
  decide +kernel

private theorem first2p0 : piece tableII 2 0 64 = true := by decide +kernel
private theorem first2p64 : piece tableII 2 64 64 = true := by decide +kernel
private theorem first2p128 : piece tableII 2 128 64 = true := by decide +kernel
private theorem first2 : tailCheck tableII 2 0 = true := by
  apply stitch tableII 2 0 64 first2p0
  apply stitch tableII 2 64 64 first2p64
  apply stitch tableII 2 128 64 first2p128
  decide +kernel

theorem first_sound : sound tableII = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨first0, first1⟩, first2⟩
#print axioms first_sound

private theorem second0p0 : piece tableIII 0 0 64 = true := by decide +kernel
private theorem second0p64 : piece tableIII 0 64 64 = true := by decide +kernel
private theorem second0p128 : piece tableIII 0 128 64 = true := by decide +kernel
private theorem second0p192 : piece tableIII 0 192 64 = true := by decide +kernel
private theorem second0p256 : piece tableIII 0 256 64 = true := by decide +kernel
private theorem second0 : tailCheck tableIII 0 0 = true := by
  apply stitch tableIII 0 0 64 second0p0
  apply stitch tableIII 0 64 64 second0p64
  apply stitch tableIII 0 128 64 second0p128
  apply stitch tableIII 0 192 64 second0p192
  apply stitch tableIII 0 256 64 second0p256
  decide +kernel

private theorem second1p0 : piece tableIII 1 0 64 = true := by decide +kernel
private theorem second1p64 : piece tableIII 1 64 64 = true := by decide +kernel
private theorem second1p128 : piece tableIII 1 128 64 = true := by decide +kernel
private theorem second1p192 : piece tableIII 1 192 64 = true := by decide +kernel
private theorem second1p256 : piece tableIII 1 256 64 = true := by decide +kernel
private theorem second1p320 : piece tableIII 1 320 64 = true := by decide +kernel
private theorem second1p384 : piece tableIII 1 384 64 = true := by decide +kernel
private theorem second1p448 : piece tableIII 1 448 64 = true := by decide +kernel
private theorem second1p512 : piece tableIII 1 512 64 = true := by decide +kernel
private theorem second1p576 : piece tableIII 1 576 64 = true := by decide +kernel
private theorem second1p640 : piece tableIII 1 640 64 = true := by decide +kernel
private theorem second1p704 : piece tableIII 1 704 64 = true := by decide +kernel
private theorem second1p768 : piece tableIII 1 768 64 = true := by decide +kernel
private theorem second1p832 : piece tableIII 1 832 64 = true := by decide +kernel
private theorem second1p896 : piece tableIII 1 896 64 = true := by decide +kernel
private theorem second1p960 : piece tableIII 1 960 64 = true := by decide +kernel
private theorem second1p1024 : piece tableIII 1 1024 64 = true := by decide +kernel
private theorem second1p1088 : piece tableIII 1 1088 64 = true := by decide +kernel
private theorem second1p1152 : piece tableIII 1 1152 64 = true := by decide +kernel
private theorem second1p1216 : piece tableIII 1 1216 64 = true := by decide +kernel
private theorem second1p1280 : piece tableIII 1 1280 64 = true := by decide +kernel
private theorem second1p1344 : piece tableIII 1 1344 64 = true := by decide +kernel
private theorem second1p1408 : piece tableIII 1 1408 64 = true := by decide +kernel
private theorem second1p1472 : piece tableIII 1 1472 64 = true := by decide +kernel
private theorem second1p1536 : piece tableIII 1 1536 64 = true := by decide +kernel
private theorem second1p1600 : piece tableIII 1 1600 64 = true := by decide +kernel
private theorem second1p1664 : piece tableIII 1 1664 64 = true := by decide +kernel
private theorem second1 : tailCheck tableIII 1 0 = true := by
  apply stitch tableIII 1 0 64 second1p0
  apply stitch tableIII 1 64 64 second1p64
  apply stitch tableIII 1 128 64 second1p128
  apply stitch tableIII 1 192 64 second1p192
  apply stitch tableIII 1 256 64 second1p256
  apply stitch tableIII 1 320 64 second1p320
  apply stitch tableIII 1 384 64 second1p384
  apply stitch tableIII 1 448 64 second1p448
  apply stitch tableIII 1 512 64 second1p512
  apply stitch tableIII 1 576 64 second1p576
  apply stitch tableIII 1 640 64 second1p640
  apply stitch tableIII 1 704 64 second1p704
  apply stitch tableIII 1 768 64 second1p768
  apply stitch tableIII 1 832 64 second1p832
  apply stitch tableIII 1 896 64 second1p896
  apply stitch tableIII 1 960 64 second1p960
  apply stitch tableIII 1 1024 64 second1p1024
  apply stitch tableIII 1 1088 64 second1p1088
  apply stitch tableIII 1 1152 64 second1p1152
  apply stitch tableIII 1 1216 64 second1p1216
  apply stitch tableIII 1 1280 64 second1p1280
  apply stitch tableIII 1 1344 64 second1p1344
  apply stitch tableIII 1 1408 64 second1p1408
  apply stitch tableIII 1 1472 64 second1p1472
  apply stitch tableIII 1 1536 64 second1p1536
  apply stitch tableIII 1 1600 64 second1p1600
  apply stitch tableIII 1 1664 64 second1p1664
  decide +kernel

private theorem second2p0 : piece tableIII 2 0 64 = true := by decide +kernel
private theorem second2p64 : piece tableIII 2 64 64 = true := by decide +kernel
private theorem second2p128 : piece tableIII 2 128 64 = true := by decide +kernel
private theorem second2 : tailCheck tableIII 2 0 = true := by
  apply stitch tableIII 2 0 64 second2p0
  apply stitch tableIII 2 64 64 second2p64
  apply stitch tableIII 2 128 64 second2p128
  decide +kernel

theorem second_sound : sound tableIII = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨second0, second1⟩, second2⟩
#print axioms second_sound

end Design13.HostParity
