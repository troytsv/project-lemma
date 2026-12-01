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
theorem first_sound : sound tableII = true := by decide +kernel
theorem second_sound : sound tableIII = true := by decide +kernel
#print axioms first_sound
#print axioms second_sound
end Design13.HostParity
