# Check the examples

Run `python3 -B examples.py` from this directory with Python 3.11 or later and a C11 compiler named `cc` on the path. The check compiles [engine.c](engine.c) in a temporary directory. Use `--cc clang` to choose another compiler. With the Windows Lean 4.36.0 distribution, use `--cc path/to/clang.exe --lean-clang`. Run Python with assertions enabled.

## What is computed?

For offset ten the program examines the following openings. The last column gives the last opening in the finite search.

| First generator | Winning openings | Last tested |
|---:|---|---:|
| 29 | 338, 340, 342 | 395 |
| 31 | 443, 445, 447, 449 | 504 |
| 36 | None | 449 |
| 37 | 533, 535, 537, 539 | 606 |
| 38 | 529, 566 | 604 |

The C program evaluates positions in order of their least missing positive element. For a fixed least missing element $r$, a binary decision diagram records the outcome as a function of the surviving elements $r+d$ for gaps $d$. A move below $r$ lowers this index. A move above $r$ leaves the index fixed and removes at least one survivor.

[The Python program](examples.py) builds the semigroup by addition and makes moves by deleting translates. It reads the diagrams and checks each opening against the list from C and the expected values. When the first winning opening is $x$, a move at any $y\ge x+2a$ leaves $x$ as a winning reply, since $y-x$ belongs to the semigroup. At 36, the check uses a silent prefix and a paired ray. The proof for arbitrary sizes is in the [Lean companion](../formal/README.md).

At $(a,c)=(37,10)$ the four openings lead to 2,140 possible attacks. Counting replies separately for each history gives 14,922 winning answers. The test also detects a conflict for any fixed reply rule after 533. Both 103 and 104 require the reply 38. After 103 and 38, the move 104 remains legal but 38 has gone.

The last calculation uses the opening formulas as input. It minimizes the size of one list meeting the winning sets for all winnable offsets up to 20. The program records which offsets each number covers, then minimizes over unions of those sets. The answers are four at 77 and eight at 78. This checks the list calculation separately from the proof of the opening formulas.

## Source archive and proof receipt

The [release workflow](../../../.github/workflows/interval-chomp-openings.yml) invokes [audit_exact_archive.py](audit_exact_archive.py) on a ZIP generated from the specified Git commit. Run this script from the full repository with `--help` for its arguments. It compares the release to the Git tree, checks each source including the modules stored in XZ streams, and can match a referee receipt to that exact ZIP. The game checks and Lean replay work from the extracted ZIP without a Git checkout.
