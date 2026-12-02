# Halving Affine Triple Designs on Sixteen Points

**Problem 013.** Can every triple on sixteen points occur in exactly five of eighty distinct seven-point blocks? The unrestricted question remains open. This paper settles a specific construction route. Every index-ten design invariant under the specified affine group of order 80 belongs to one isomorphism class, and none of these hosts contains an index-five subdesign. A selection of blocks may be completely asymmetric.

The main result, proof and its historical comparison are in the [manuscript](paper/paper.pdf). A [plain-language guide](GUIDE.md) explains the parity argument. The [formal verification instructions](formal/VERIFICATION.md) cover the end-to-end Lean proofs, the independently stated theorem contracts and the altered-input controls. The [publication record](PUBLICATION.md) records the release stage.

Run `python3 -B checks/verify.py` and `python3 -B checks/affine.py` for the independent physical incidence and isomorphism checks. Both use only the Python standard library.
