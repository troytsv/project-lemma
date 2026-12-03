# A fractional completion with a prescribed neighbourhood

Run `python3 -I -B verify.py` in this directory. The checker uses the Python standard library and integer arithmetic.

[The witness](positive-13.json) lists the 35 six-point masks on points 0 through 14. Adding point 15 to each gives the blocks with weight one. Each exterior row lists a seven-point mask and a numerator over the common denominator 519813860918. An unlisted block has weight zero. Bit (i) of a mask records membership of point (i).

The checker reconstructs the 35 masks from the cyclic Lee code and the four transpositions in the paper. It verifies pair counts, the ordinary triple histogram, distinctness of the blocks, the weight bounds, and the total weight on each of the 560 triples. It also changes a numerator and requires the incidence check to reject it. An integral solution would require choosing 45 whole exterior blocks.
