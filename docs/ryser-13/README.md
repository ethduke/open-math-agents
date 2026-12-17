# Ryser's minimum permanent problem at (13, 4, 1)

Computer-assisted proof draft for review, prepared with OpenAI Codex.
This covers a single parameter triple of the [Left to Solve problem](https://lefttosolve.com/p/minc-ryser-design-minimum-permanent).
The general conjecture remains open. The argument has no Lean formalization or external peer review.

For **every** binary 13 by 13 matrix with row and column sums four, let $C$ count
all-one two-by-two submatrices, with each pair of rows and columns unordered.
The proposed bound is

$$\operatorname{per}(A)\ge 3852+37C/50.$$

Equality holds exactly for the incidence matrix of the projective plane of
order three, up to independent permutations of the rows and columns.

[Yair Lavi](https://yair-lavi.com/mincs-list/conjecture-5/index.html) proves a
sharper local bound of 3884 for non-designs within two switches of the plane
and also for non-designs with $C\le5$. His overlap statistic equals $C$ since
the 78 pairwise row overlaps sum to 78. Here there is no restriction on
distance, overlap, or repeated rows or columns. [Wang and Zhu](https://hexagonmath.org/2611.01332v1)
treat the separate line-sum-nine case.

## Checking the argument

Read [the mathematical argument](ryser13.tex) or compile it with pdflatex.
Run the following from this directory with Python 3.10 or later.
Only the standard library is needed.

    python3 -S verify.py
    python3 -S tests.py

The first command checks the certificate. The second runs optional examples
against a separate permanent recurrence. The verifier uses 4,711 integer
multipliers in weights.json. They were found by numerical optimization.
The check uses exact integers and charges every negative residual against
the full mass of its family.

Sections 1–4 derive the identities and prove enumeration coverage.
For review, compare the histogram and transition identities with
`vertex` and `step`, the neighborhood counts with `profile`, and row orbits
after deletion with `canonical` and `pattern`. Averaging over both orientations
is essential for the transposition identities.

Section 5 combines the residuals. Expected lower bound on $10^{15}\operatorname{per}(A)$ is

    3851999908328625413 + 743921398305055 C.

This gives the strict inequality for every positive integer C. The zero-cycle
case uses a separate incidence argument and an exact evaluation in Section 5.
