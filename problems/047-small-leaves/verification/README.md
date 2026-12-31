# Local examples and boundary tests

Run the standard-library [script](examples.py) with Python 3.11 or later from the repository root.

```sh
python3 -I -B -X utf8 problems/047-small-leaves/verification/examples.py
```

* **Seven points.** The five triples from the paper leave a six-cycle. The script checks the relabelling against the [earlier example](../PRIORITY.md). A different six-triple packing is completed by the triple $cde$. Appending $gda$ to the five triples repeats the block $adg$ in reverse order.
* **Eight points.** The bit rule gives 14 blocks. Removing 0123 and 0145 leaves just those two possible additions. Every one of the 56 absent blocks gives a valid exchange to an eleven-block packing that admits no further addition.
* **Divisibility.** The three isolated edges $05,14,23$ have the right total for one triangle but every vertex has odd degree. At strength three, eight triples choosing one label from each of three disjoint pairs violate only the point test. Eight consecutive triples on a cycle of length eight violate only the pair test.
* **Signs and repeats.** At strengths two through five the script subtracts the central boundary from the sum of its replacements. It tests the weight, all divisors and the absence of an available block. A doubled replacement block shows why a table with multiplicities can have an entry greater than one.

The finite examples test the interpretation of the [general Lean proofs](../formal/README.md). They impose no order bound on those proofs.
