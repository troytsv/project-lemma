# Checking the 4,096-person example

Run `python3 -I -B -X utf8 examples.py` from this directory using Python 3.11 or later. [The program](examples.py) prints six comparisons. It uses the standard library. Its `blocks()` iterator gives the actual blocks as bit masks. Bit $i$ is set if person $i$ belongs to the block, starting with bit zero.

## The two sides of each equation

Write $i=512x+64y+z$ with $x,y$ three-bit vectors and $z$ a six-bit vector. Append $x\cdot y$ to the twelve bits. A target of thirteen people has at most twelve differences from its first member, so some nonzero linear form on the thirteen bits is constant on it.

The program constructs all 16,382 sides. Of these, 16,254 already have size 2,048. The other 64 pairs come from $x\cdot y+a\cdot x+b\cdot y$. Translating $x$ by $b$ and $y$ by $a$ shows that the side with value $a\cdot b$ has 2,304 people. The opposite side has 1,792. The value is one in 28 pairs. Taking $a=b=(1,0,0)$ exposes the error in always repairing the zero side.

Pad each short side by 256 people. Split each large side into 36 cells of 64 people with fixed $(x,y)$. Each replacement block omits four whole cells.

| Component | Cells per vertex | Omitted vertices | Blocks | Minimum number of vertices meeting all omissions |
| --- | --- | --- | --- | --- |
| Triangle | 2 | Each pair | 3 | 2 |
| Complete graph on four vertices, twice | 2 | Each pair | 6 per copy | 3 per copy |
| Fano plane, twice | 1 | Each complement of a line | 7 per copy | 3 per copy |

The components have disjoint vertices. Meeting all 29 omissions requires people on at least $2+3+3+3+3=14$ vertices. Every thirteen people in a large side therefore survive together in some block. The script checks the minimum on every component and a failure after removing a triangle edge. The resulting list has $16254+64+64\cdot29=18174$ blocks before any deduplication. [The formal proof](../formal/README.md) proves the bound without enumerating the targets. The program also evaluates Morello's Theorem 12 at the same parameters.

## Lower comparisons

The ceiling recursion ends in $1023,2048,4099,8201,16402$. The first of these is exact division, since $4092\cdot511=2044\cdot1023$. For separate repair allowances the coefficient $\binom{14}{3}+13$ is 377. This price is measured from the number of original sides. The lower bound with sharing starts at strength 64. At strength 64 and with at most two edits, its excess over $2^{65}-2$ is at least 108 for $g=3$ and at least 324 for $g=4$.

For six people and triples, try giving everyone the zero label in three dimensions. The seven nonzero normals give seven copies of one full row and seven empty rows. A separate plan counts $7(20+1)=147$ slots. One family of all 20 triples works for every copy. This is why the paper uses a different argument once sharing is allowed.

[The hosted log reader](hosted_replay.py) compares the command, object and audit records with a pinned source tree. [The archive check](audit_exact_archive.py) also compares the packaged files with Git. Authentication of a run and its artifacts is a separate step.
