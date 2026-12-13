# Constructing a longest path

Run the following commands here with Python 3.10 or later. The programs use only the standard library.

    python construct.py 8 15
    python construct.py 8 21 --list
    python construct.py 7 40 --mask 16384

The first prints 111 visits. The second prints 159 coordinates in order. The third switches visit 128 from B19 to F19 in the seven-row example. Rows start at A, columns at zero, visit numbers at one. A dot denotes an omitted square.

[Open the interactive board](choices.html) locally in a browser to change the 30 choices at width 40. The lowest bit selects the leftmost inserted column, column 5. Thus bit 14 selects column 19. Changes leave both endpoints and all other visits in place. A nonzero mask requires a seven-row board with at least one insertion.

The [seven-row](seven.txt) and [eight-row](eight.txt) tables give width, cut column and visits in order. A zero cut means no insertion. The constructor expands a crossing into alternating jumps in a single pass. The checks independently insert six columns at a time.

    python seven.py
    python verify.py
    python check_construction.py

The last program compares the two expansion methods up to 20 insertions per starting path and checks every one- and two-insertion mask. The proof for arbitrary widths is in [Section 5](../paper/paper.pdf#page=5).
