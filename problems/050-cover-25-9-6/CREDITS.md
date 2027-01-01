# Contributions and licenses

Troy Valiyaparampil directed the research, assigned the derivation and formal verification to separate teams and set the verification standards.

Ava, an AI assistant, and her team supplied the initial matching argument, worked out the cancellation of intersection counts and wrote the Lean proof. Digger, an OpenAI Codex agent, developed the simultaneous tests on eight-sets. Other Codex agents bounded the combined transfers to each link, developed the estimates by hand, wrote the checking programs and drafted the paper and companion material.

Section 3 uses the products of coordinate differences from [Yuval Filmus, Definition 2.2](https://arxiv.org/abs/1406.0142v2). The calculation in [`Hodge.trace_le` in constantterm/gln, lines 24–33](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/RationalPoints/Duality/BesselInequality.lean#L24-L33) suggested testing the three squares against auxiliary vectors in Section 4. The [proof modules](formal/sources.json) use Lean and Mathlib and import no proof code from that repository or from other Project Lemma papers.

The [paper](paper/paper.pdf) derives the comparison bound of 2,112 from Daniel Horsley and Rakhi Singh's Theorem 18(a) and cites Daniel Gordon's archived covering data. The [verification record](PUBLICATION.md) gives the exact statement and the scope of the local checks.

The manuscript and original documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original program and Lean sources use the [MIT License](../../LICENSE). Third-party works retain their own terms.

[How Project Lemma uses AI](../../AI_DISCLOSURE.md)
