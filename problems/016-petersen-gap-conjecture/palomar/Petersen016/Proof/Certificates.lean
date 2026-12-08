module

public import Petersen016.Proof.PeriodInsertion

@[expose] public section

namespace PetersenGap.Certificates

/-- Read two ternary rows, least significant digit first. -/
def ternaryWord (a b i : ℕ) : Col :=
  (⟨a / 3^i % 3, Nat.mod_lt _ (by decide)⟩, ⟨b / 3^i % 3, Nat.mod_lt _ (by decide)⟩)

def word : ℕ → ℕ → ℕ → Col
  | 5, 1 => ternaryWord 0 192
  | 7, 1 => ternaryWord 0 1731
  | 10, 4 => ternaryWord 35872 14207
  | 12, 4 => ternaryWord 397492 172013
  | 13, 5 => ternaryWord 128550 55422
  | 14, 4 => ternaryWord 542410 3558983
  | 14, 6 => ternaryWord 556017 1948783
  | 15, 4 => ternaryWord 4927172 11522868
  | 15, 6 => ternaryWord 74423 2018712
  | 16, 6 => ternaryWord 3398769 21006437
  | 17, 4 => ternaryWord 64071194 34279486
  | 19, 7 => ternaryWord 1160445427 1052231552
  | 19, 8 => ternaryWord 535582931 728347483
  | 20, 4 => ternaryWord 43230980 2980361235
  | 20, 6 => ternaryWord 1726921596 2550451232
  | 21, 6 => ternaryWord 3421341079 6699338406
  | 21, 8 => ternaryWord 4815785 994215516
  | 21, 9 => ternaryWord 2367616097 3496963653
  | 23, 4 => ternaryWord 79436637339 4743644076
  | 23, 6 => ternaryWord 1000400819 35516380716
  | 25, 4 => ternaryWord 670310805402 158211065844
  | 25, 6 => ternaryWord 646164422716 760015254949
  | 25, 9 => ternaryWord 26288188853 12144687520
  | 25, 10 => ternaryWord 12922061648 288717332148
  | 25, 11 => ternaryWord 560897160542 752986394827
  | 26, 8 => ternaryWord 659150631905 1795209335577
  | 28, 4 => ternaryWord 11529589091016 10355079686158
  | 28, 6 => ternaryWord 14237023980690 252345628386
  | 28, 8 => ternaryWord 5048845848433 22282056279414
  | 30, 6 => ternaryWord 73810642888086 42368798984022
  | 31, 11 => ternaryWord 85117344199021 366369635591815
  | 31, 14 => ternaryWord 243115311711018 194160900929414
  | 32, 6 => ternaryWord 669080608488294 92375022133218
  | 32, 10 => ternaryWord 15289938909352 516490683088197
  | 35, 6 => ternaryWord 20488603621785159 39693936961684548
  | 35, 15 => ternaryWord 12494968897999383 2059027550068249
  | 37, 6 => ternaryWord 35445318371008372 109849720113004437
  | 37, 13 => ternaryWord 31983498943487840 16402746499213431
  | 37, 17 => ternaryWord 125738579295185959 6137476650038502
  | 42, 6 => ternaryWord 9455962023710944635 18974129070532189821
  | 43, 15 => ternaryWord 8256312818364922187 256124519842530823338
  | 43, 20 => ternaryWord 81091290948246763416 220652162048696619682
  | 12, 2 => ternaryWord 106288 458367
  | 13, 2 => ternaryWord 1000142 1554464
  | 15, 2 => ternaryWord 11113759 9329741
  | 18, 2 => ternaryWord 191934345 184108138
  | 5, 2 => ternaryWord 81 7
  | 7, 2 => ternaryWord 1558 3
  | 8, 2 => ternaryWord 5801 3885
  | 9, 2 => ternaryWord 1711 4428
  | 10, 2 => ternaryWord 37820 50273
  | 11, 2 => ternaryWord 104802 157139
  | 14, 2 => ternaryWord 4602158 3680392
  | _, _ => ternaryWord 0 0

theorem step_two (n : ℕ) (hn : 4 < n) (h6 : n ≠ 6) :
    HasGapLabeling (petersen n 2) 3 := by
  by_cases early : n=5 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=14
  · apply goodWord_hasThree (by decide) hn (w := word n 2)
    rcases early with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have bases : ∃ u r : ℕ, (u=12 ∨ u=13 ∨ u=18 ∨ u=15) ∧ n=u+4*r := by
    have : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases this with h|h|h|h
    · exact ⟨12,n/4-3,by decide,by omega⟩
    · exact ⟨13,n/4-3,by decide,by omega⟩
    · exact ⟨18,n/4-4,by decide,by omega⟩
    · exact ⟨15,n/4-3,by decide,by omega⟩
  obtain ⟨u,r,hu,rfl⟩ := bases
  have seed : GoodWord u 2 (word u 2) ∧ matchingPrefix 6 4 (word u 2) := by
    rcases hu with rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨v,hv,_,_⟩ := extendByPeriod (d:=4) (by decide : 0<2) (by omega : 3*2+4≤u)
    (word u 2) seed.1 seed.2 r
  exact goodWord_hasThree (by decide) hn hv

end PetersenGap.Certificates

