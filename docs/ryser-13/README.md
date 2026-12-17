# Ryser's minimum permanent problem at (13, 4, 1)

Computer-assisted proof draft for review, prepared with OpenAI Codex.
This covers a single parameter triple of the [Left to Solve problem](https://lefttosolve.com/p/minc-ryser-design-minimum-permanent).
The general conjecture remains open. The minimum, quantitative bound and equality case have standalone Lean proofs. External peer review is pending.

For **every** binary 13 by 13 matrix with row and column sums four, let $C$ count
all-one two-by-two submatrices, with each pair of rows and columns unordered.
The bound is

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

## Lean verification

The final results are in `Finished.lean`. The full build below was tested with
Lean 4.33.1 and the corresponding local Left to Solve Mathlib environment.
The standalone namespace copies the four definitions from the upstream
statement so that checking the file does not require importing any open problem.

* `design` and `plane_per` prove that the cyclic difference set {0,1,3,9}
  gives a design with permanent 3852. The evaluated sign tree uses kernel
  reduction. The full permutation sum is connected to it by `glynn`.
* `objective` proves the degree-histogram formula on sets of size at most
  six. `deletion`, `middle`, `weighted_edges`, `weighted_back` and
  `marked_swap` prove counting identities before grouping by symmetry.
* `design_iff` proves that zero cycles is equivalent to the design identity for eligible matrices. The cycle count sums the number of pairs of common columns over strictly increasing row pairs. `minimizer_is_design` uses the certificate hypothesis to rule out every non-design.
* `System.bound` proves the dual bound for any system satisfying
  `System.Valid`. It checks the arithmetic of all 20 mass corrections.
  Integrality already implies the lower bound 3852 even at zero cycles.
  The final proof uses the concrete score identity and does not require
  the abstract system as an input.

## Enumeration and certificate replay in Lean

The Lean 4.33.1 kernel checks these coverage results without trusting the
executable, Python, or an external pattern list.

* `Coverage.lean` proves by induction that adding a column commutes with row
  relabeling and with a permutation of the old columns. It proves that
  sorting, removing duplicates and choosing a representative preserve coverage.
* `MatrixCoverage.lean` starts from `Lambda A 4`. For every list of up to five
  distinct column indices, `matrix_coverage` proves that its restriction is
  related by row and column permutations to a member of `level`. Columns with
  equal entries can have different indices.
* `Counts.lean` proves `hist_coverage`, `transition_coverage` and
  `profile_coverage`. The latter applies the orbit theorem to the transpose
  and shows that the distinguished full mask survives relabeling.

Run the build from a clean copy. It writes compiled Lean files next to the source files. To replay, use a Mathlib environment with this directory on LEAN_PATH.
For example, from a compatible Mathlib project set D to the absolute path
of this directory and run the following in a shell.

    export LEAN_PATH="$(lake env printenv LEAN_PATH):$D"
    cd "$D"
    sh build.sh

Run the following optional executable diagnostics separately.

    lean --run Check13.lean weights.json
    lean RunTest.lean

`Orbit.lean` supplies the shared generators. `Check13.lean` reads the 4,711
integer weights, recomputes all 20 minima and fails if the counts or minima
differ. The fifth stage generated 33,670 extensions and retained 5,421
representatives. The profile check used 93 representatives. The replay
reproduced all the minima in Section 5.

## Main theorems

The entry point is `Ryser13.Replay.ryser_13_4_1` in Finished.lean.
It proves the design minimum over every matrix in `Lambda A 4`, with no
certificate hypothesis. The file also proves the following results.

* `minimum_iff_design` gives the lower bound 3852, with equality exactly
  for designs. `minimum_iff_plane` gives the equivalent characterization
  by independent row and column permutations of the explicit plane.
* `sharp_13_4_1` gives the integer inequality
  $50\operatorname{per}(A) \ge 50 \cdot 3852 + 37C$ and characterizes equality.
* `all_checks` verifies all 20 minima. `cancellation` proves the weighted
  identity independently of them.

The kernel reports only `propext`, `Classical.choice` and `Quot.sound` for
the final results. Remaining.lean records an intermediate reduction used
during development. Its two checks are discharged in T6 and F5.

| Family | Kernel-checked minima | Files |
| --- | --- | --- |
| Histograms | N0–N6 | Low.lean, UpperN.lean |
| Transitions | T0–T6 | Low.lean, T3.lean, T4.lean, T5.lean, T6.lean and their imports |
| Restrictions | F1–F5 | Low.lean, LevelThree.lean, Min4.lean, F5.lean |
| Profiles | P | Min4.lean |

`Literal.lean` constructs a closed tree of integer weights from weights.json.
The elaborator supplies data only. When the file changes, rebuild Literal and
its dependents. The kernel checks the constants and evaluates the indicated
minima on the tree. LevelThree and UpperN split expensive reductions into
smaller equalities, checking intermediate lists against their generators.
`SmallLevels.lean` also checks the first three representative counts.

For T3, `Transition3.lean` first proves that the input list equals the actual
transition generator. `Pieces.lean` generates one kernel check per entry.
The twelve TPart modules are separate compilation units to limit peak memory
and allow independent retries. The serial build takes several minutes.
`Lemmas.lean`, `Combine.lean` and `T3.lean` assemble the 249 inequalities,
verify an attaining witness and conclude the exact minimum.

`Residual.lean` sums over actual subsets, transitions, restrictions and
centers. It proves the lower bound on the sum of scores from the minima,
using the coverage lemmas. `CycleEquation.lean` identifies the two-column
histogram statistic with the matrix's four-cycle count by double counting.
`Baseline.lean` proves the exact decomposition of each score into the
permanent, constant, cycle term and remaining weighted counts. This route
bypasses the earlier abstract `System.Valid` interface.

`TestMin.lean` proves that a successful Boolean test implies all 20 minimum
equalities. `RunTest.lean` evaluates that test as a diagnostic. Executing it
supplies no proof term. Unique.lean now proves the classification independently of the minima.


The four-column proof splits by the 30 three-column representatives.
Blocks and the Parents modules compute the extensions. Merge4 proves that
deduplicating the combined outputs yields precisely the list used in Min4.
The Shapes modules check 326 residuals in batches of five. The Profile
modules check each of the 93 full-mask profiles individually. Assemble4 and
Min4 combine the inequalities and verify witnesses for both exact minima.

## Transition and rectangle cancellation

LargeT, List4, T4Proof and the LPart modules check all 771 inputs for
T4. The build uses one proof per input. Use one Lean worker per process
to keep memory bounded. Each LPart file is independent after LargeT.

Shift and Flows identify the enlarged and complementary histograms and
establish both weighted edge identities. Net telescopes the transition
terms across sizes zero through six. Selections proves the multiplicity
formula for arbitrary row choices. Rectangles, Marked, MarkSum and RectCancel
apply it to both rectangle families, including the exclusion of the marked
row. The kernel now proves both cancellations under transposition.

## Weighted cancellation

`Ryser13.Replay.cancellation` in Cancellation.lean proves
`∀ A, Lambda A 4 → Balance cert A`. It has no minimum assumptions.

Bits through Invariant show how each representative describes a reordering
of the restriction. Deleting a bit removes its column. The canonical key
and the smallest row label among tied permutations are independent of the
ordering. Extension and ShapeCancel use these facts to telescope the
restriction weights over sizes one through five.

Subs and ProfileSum account for the subsets of each neighborhood, including
multiplicity when masks repeat. Stars counts full supports and their marked
deletions. The only terms left in one orientation are the difference between
the full support rewards for the transpose and those for the original matrix.
They cancel on adding the two orientations.

## Transitions and equality

T5 checks the 1,187 transition inputs, including a witness attaining the
minimum. The FivePart files split these computations into independent
proofs. Files ending in A and B are checked before their parent module.

Latin, Frame and Unique classify the designs. Choose a line at infinity,
label the three remaining lines through each of its four points, and use
two pencils to index the nine affine points. The other two pencils give
orthogonal Latin squares of order three. Normalizing the squares gives
the same incidence relation for every design. The theorem
`Ryser13.Geometry.unique` proves equivalence by independent row and column
permutations. `per_eq` proves invariance of the permanent under them.

Sharp derives the quantitative bound and equality case from the minima.
Finished.lean applies Sharp to the concrete checks.

## The last two finite checks

T6 proves the lower bound for each of the 1,367 transitions and checks a
witness. F5 proves the exact minimum over the original `level 5`, including
a witness for −1,685,682. The expensive checks are divided into independent
files. A sequential replay can take several hours. Keep the working directory
fixed so that Lean can read both weights.json and five.txt.

Thin chooses one ordering of equal input masks when adding a column.
`thin_cover` and `thin_sound` prove both directions of this reduction up to
row order. AnyShape proves that the cost is invariant under relabeling for
all bounded lists of 13 masks, without assuming a completion to a regular
matrix. Routes checks the 326 lists of extensions. Each hint encodes an index
of a checked row and one of the 120 column permutations. The kernel verifies
that applying that permutation and sorting actually produces that row.

The first 5,421 lines of five.txt supply the proposed rows. The next 326
supply permutation hints in parent order. FiveRows and the FiveA modules
prove the inequalities for every proposed row. The MapFive modules verify
all routes. The proof uses neither uniqueness nor completeness of the rows
as an assumption. To regenerate the hints after building Thin, run
`lean Generate5.lean` in a scratch copy. The generator is optional.
