# Priority review

Checked 2026-12-01 UTC. This investigation gives exact maximum sizes, measured in distinct squares visited, for open zebra paths on four boards.

| Board | Maximum squares | Earlier results identified |
| --- | ---: | --- |
| 5×11 | 54 | Jelliss ruled out an open tour by forcing a four-cycle. Kumar studied longest paths in the range containing this board. |
| 5×12 | 59 | Jelliss ruled out a closed tour and explicitly left the open case requiring a further argument. Kumar studied longest paths in the range containing this board. |
| 5×13 | 63 | Jelliss ruled out an open tour by forcing an eight-cycle. Kumar studied longest paths in the range containing this board. |
| 15×9 | 133 | Kumar published a study of 9×n boards. The results on 9×15 could not be verified from accessible sources. |

Nur Narimah Mohd Yusof, Siew Hui Ong and Kok Bin Wong, *Mathematics* 14 (2026), article 2601, exclude 5×11, 5×12 and 5×13 in Theorem 7, and all four boards in Theorem 8. Their Figure 12 gives two disjoint paths covering 5×11. These are scope exclusions in that article's open-tour classification. [Version of record](https://doi.org/10.3390/math14142601)

George Jelliss documents the forced-cycle arguments on p. 31 of *Knight's Tour Notes*, no. 10 (2019). His revised *Leapers at Large* also reports that the first of Kumar's 2022 papers studies the longest paths on 5×6 through 5×15. [Knight's Tour Notes](https://www.mayhematics.com/ktn/KTN10_Leapers.pdf#page=31) · [Leapers at Large](https://www.mayhematics.com/t/pl.htm)

Awani Kumar lists the following studies in his own later bibliography. Their full texts were unavailable in the bounded search. [Kumar's bibliography](https://www.scottishcca.co.uk/members/mag170.pdf#page=39) · [idee & form publisher](https://www.kunstschach.ch/idee_form.html)

- *Studies in Tour of Zebra {2,3} on 5xn board*, *idee & form* 153 (January 2022), 5187–5189.
- *Further Studies in Tour of Zebra {2,3} on 5xn board*, *idee & form* 156 (October 2022), 5286–5290.
- *Studies in Tour of Zebra {2,3} on 9xn board*, *idee & form* 159 (July 2023), 5405–5408.

The indexed searches of puzzle literature and recent AI work did not resolve priority for these exact sizes. The Left to Solve query for “zebra open knight tour rectangular chessboards” returned unrelated, truncated results. A search of the associated GitHub repository found no open pull request targeting the main branch with `math14142601` in the title. These searches cover indexed results within those scopes. The degree and cut conditions used in the certificate proof are classical. The contribution here is independently checkable paths and integer certificates for the four stated maxima. Historical priority for the exact values remains undetermined. [Left to Solve](https://lefttosolve.com/) · [GitHub search target](https://github.com/lefttosolve2/open-math-agents) · [Dantzig–Fulkerson–Johnson](https://doi.org/10.1287/opre.2.4.393)
