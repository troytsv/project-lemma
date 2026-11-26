# Scaled rigidity Lean replay

2026-11-25. Lean 4.36.0 for Windows, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Mathlib 4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The run used the existing package builds under the Problem 001 formal workspace and the local unpacked Lean executable. It freshly checked the source module using those prebuilt dependencies. The first-checkpoint module informed the incidence count and is not an import.

The module proves that for every positive natural n, nine arbitrary finite subsets on each side of the 16n by 20n rectangle with total block capacity at most 12n and full cross coverage force 3 to divide n. It also proves that every block's side cardinalities, multiplied by three, equal 16n and 20n. The square-sum equality argument verifies rigidity with integer arithmetic. The construction, the eight-block bound, the exact covering profile, and the general grid criterion remain ordinary proofs in SCALED-COVERS.md.

From the Project Lemma workspace root, the replay command is

```powershell
$old = 'project-lemma/problems/001-mills-number-14/formal'
$paths = @((Resolve-Path "$old/.lake/build/lib/lean").Path)
$paths += Get-ChildItem "$old/.lake/packages" -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
  Where-Object { Test-Path $_ }
$env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
& '.tools/lean-4.36.0-windows/bin/lean.exe' -j1 -DwarningAsError=true `
  'project-lemma/problems/002-cover-40-12-2/checkpoint2/bipartite/Scaled.lean'
```

Source SHA-256 `8f7e9c68a82843f5dc46e3ddc1399526f72b82cbc76984106e0449d9b4817381`.

Successful run exited zero in 9.3125 process CPU seconds. Two earlier attempts were timed at 13.59375 and 8.96875 CPU seconds. A duplicate failed attempt was launched without a process timer. The final axiom check printed

```text
'CoverForty.scaled_nine_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
```
