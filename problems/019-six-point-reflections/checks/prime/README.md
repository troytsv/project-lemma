# Offline prime classification checks

From the problem directory, run `python -B checks/prime/run.py` with Python 3.10 or later and Node.js 18 or later. Assertions must be enabled. The checks use only the included data and the standard libraries. The runner writes its altered inputs to a temporary directory.

- Regenerate the 38 residue certificates for primes from 29 through 211 by checking the allowed five-point bases and 316,371 sixth-point extensions. Compare the generated Lean source to the supplied source, with line endings normalized by Python's text reader.
- Independently search all 53 prime fields through characteristic 241. Compare all 430 affine classes of score at most 26 and their weighted count of 2,665,917 physical sets against the supplied enumeration. An intentionally altered orbit mass fails the comparison.
- Check the scores, affine stabilizers and orbit sizes of the 182 minimizing classes across those fields, including all 46 rows of the exceptional-prime table. Check two cases where distinct integer reflections coincide modulo an exceptional prime.

The independent search runs only through characteristic 241. The all-prime result uses the Lean transfer argument beyond that finite search.
