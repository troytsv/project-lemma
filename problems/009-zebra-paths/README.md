# Longest Zebra Paths on Four Exceptional Rectangular Boards

A zebra moves two squares in one coordinate and three in the other. The maximum number of distinct squares on one path is **54 on 5×11, 59 on 5×12, 63 on 5×13, and 133 on 15×9**.

Theorem 8 of Mohd Yusof, Ong and Wong (2026) leaves these four boards outside its scope. Jelliss had already ruled out open tours on 5×11 and 5×13 and a closed tour on 5×12. Kumar also studied five- and nine-row boards. The full texts of his three cited studies were unavailable for comparison, so priority for the exact maxima remains undetermined. [Primary paper](https://doi.org/10.3390/math14142601) · [Priority review](solution/PRIORITY.md)

Each maximum has an explicit path and a strict integer inequality ruling out a path of one more square. [Version 1.0.6 release](https://github.com/troytsv/project-lemma/releases/tag/zebra-paths-v1.0.6) (27 December 2026) · [Manuscript](paper/paper.pdf) · [Formal results](formal/Problem009.lean) · [Verification](formal/VERIFICATION.md) · [Publication record](PUBLICATION.md)
