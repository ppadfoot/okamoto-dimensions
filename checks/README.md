# Numerical certificates and independent checks

Use Python 3.9 or later with assertions enabled. All programs use only the standard library. Run each program in a fresh process in this directory.

| Command | Matching output | Verification |
| --- | --- | --- |
| `python3 certificate.py` | [certified.txt](certified.txt) | Numerical bounds of Theorem 10 using outward rounding, rational comparisons and integer square roots |
| `python3 crosscheck.py` | [checked.txt](checked.txt) | Direct signed-branch distribution function in the golden field for all 47,355 masses and all 6,765 lengths |
| `python3 measure_bounds.py` | [measures.txt](measures.txt) | Conditional entropy enclosures for Corollary 15, with two distinct symmetric laws |
| `python3 audit.py` | [audited.txt](audited.txt) | Original signed branches for both additional laws, all 98 basis entries for the two state updates per law and exact slice counts through depth 11 |

The finite checks of the slice recurrence supplement the argument for all depths in Corollary 17. The biased graph measure gives a lower bound on the dimension of the full graph. Its narrow interval is specific to the measure.

For a demonstration of the counting formula use `python3 counts.py golden 9` or `python3 counts.py 2/3 9`. The row indices are exact. The final displayed values use floating point, and the raw counts need not be monotone.
