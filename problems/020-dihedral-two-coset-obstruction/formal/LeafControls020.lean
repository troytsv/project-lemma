import OneOverlapLeaf020

open OneOverlap020.Radix

example : leafPass 3 2 5 20 41 = true := by decide +kernel
example : leafPass 3 2 5 20 42 = false := by decide +kernel
example : leafPass 7 5 10 37441 304202 = false := by decide +kernel
example : leafPass 7 5 10 266761 561746 = false := by decide +kernel
example : leafPass 7 5 10 294985 332426 = false := by decide +kernel
example : leafPass 13 10 17 23839625040 8412111679443 = false := by decide +kernel
