# The maximum order of a pair covering with sixteen blocks

For each integer $k\ge3$, put
\[
M(k)=
\begin{cases}
44,&k=13,\\
\lfloor31k/9\rfloor-\mathbf1_{k\bmod27\in\{3,7,8,9,12,13,14,18,19,23,24,25\}},&k\ne13.
\end{cases}
\]
The two [comparison statements](Lemma040Comparator/Challenge.lean) use the same bound with different conventions for blocks.

* **threshold** asks for sixteen indexed blocks on $v$ points, each of size at most $k$. Blocks may repeat or be empty. Every pair of distinct points must lie in a common block. Such a family exists exactly when $v\le M(k)$.
* **design** assumes $v\ge k$. A set of at most sixteen distinct $k$-subsets covers the pairs exactly when $v\le M(k)$. This decides whether the covering number is at most sixteen.

For $v=2$ and $k=3$, one indexed block suffices to contain the pair, while there is no three-element subset. At $k=13$ the usual formula would give 43. The exceptional 44-point construction cannot be used as an ordinary starting point for the 93-point increment. At $k=40$ the maximum is 136.

## Source and comparison

[Solution](Lemma040Comparator/Solution.lean) uses the two theorem constants in [C16Sharp](Lemma040/C16Sharp.lean) directly. Challenge imports only Mathlib. Its two placeholders belong to the comparison interface. The [numbered point model](Lemma040/C16Board.lean) and [construction data](Lemma040/C16Data.lean) belong to the proof.

This is a module conversion of the Project Lemma development by Troy Valiyaparampil with OpenAI Codex. The conversion qualifies project imports, adds public module headers and makes 108 definitions required by exported data visible. The old file name in [EightRule](Lemma040/EightRule.lean) records the origin of a rule. No separate file is needed.

With the pinned Lean 4.36.0 and Mathlib dependencies, build the two modules separately from this directory.

```sh
lake build Lemma040Comparator.Challenge
lake build Lemma040Comparator.Solution
```

The [configuration](comparator.json) pairs the declarations by name. Building them alone does not compare their types or check the permitted axioms.

## Credits

Jack Koch's [Part I](https://hexagonmath.org/2612.08755v1) gives the fractional bound, support analysis and equality cases. The ordinary construction uses his plane, matchings and complements. The 93-point packet uses his equality family at multiplicities 5, 6 and 3. The integral thresholds here cover every capacity $k\ge3$.

The 44-point covering at capacity 13 is by Jan de Heer and Steve Muir (2010). It comes from Daniel Gordon's [La Jolla Covering Repository, version 1.2.1, C(44,13,2)](https://zenodo.org/records/24119701), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The sixteen blocks are transposed to point incidence masks, preserving block and point order, with numbering starting at zero. The data retain their license. Project code is under the [MIT license](../../../LICENSE).
