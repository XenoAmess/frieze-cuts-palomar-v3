# Obstructions to Simultaneous Reduction of Frieze Quiddities Modulo Twice an Odd Prime

Jin Xu · [Preprint v3](https://doi.org/10.5281/zenodo.25636225)

These are partial formal proofs for the paper, using Lean 4.37.1 with Std.
Each project is self-contained. Run `lake build` in the desired subdirectory.
Challenge gives statement templates with deliberate proof holes.
All proof bodies are in Solution. The files are independent.

- [General statements](general/RESULTS.md) include the walk and sieve arguments, the local
  matrix estimates and the algebra of the explicit branch systems.
- [Boundary evaluations](boundary/RESULTS.md) handle the recorded systems at 3, 5 and 7.
- [Source locations](theorems.json) refer to files in the preprint supplement.

The six projects check 305 declarations and one auxiliary determinant lemma. They do not amount to a formal
derivation of all the paper's results. In particular the proofs of pair estimates,
asymptotic limits and the completeness of the graph-to-polynomial translation rely on
the paper and its computational supplement. Formal comparison does not certify that
translation or the correspondence between prose and definitions.

The original Lean code is distributed under the MIT licence. OpenAI Codex was used
in the research, programming, proof development, statement extraction and writing.

## Additional proofs

The [extension](extension/RESULTS.md) covers additional proofs included in the v3 supplement.
The additions cover solution counts, CRT strata identities, diagonal enumeration and the
four-cycle example. The source index in that directory distinguishes new proofs from the
original modules. The extension does not change the published bundle or the original projects.

## Graph arguments

The [graph project](graph/RESULTS.md) treats proper colourings on quotients,
transversals of signed vector classes, deletion of vertices of degree at most two,
partition inversion and injectivity obstructions. The graph enumeration and the
translation of remaining graphs into branch equations are still separate steps.

## Labelled sieves

The [sieve project](sieve/RESULTS.md) passes from cyclic cuts to unordered labelled
diagonals and proves the two weighted counting identities at every odd prime.
The graph counts are represented by closed walk classes grouped by initial edge.
This does not evaluate all the resulting graph counts or prove the limit laws.

## Counts from matrix words

The [numerical proofs](numbers/RESULTS.md) enumerate middle segments, prove unique
completion and count compatible profiles with multiplicities. They check the six
small-prime rows at 3 and 5 directly from the definitions and prove the two
examples modulo ten. They make no use of the residual graph table.

## Pentagon counts

The [length-five proofs](pentagon/RESULTS.md) derive both counts for every odd
prime from the original words. They classify all 31 nonempty diagonal subsets,
count each class using a signed parametrization and evaluate the four-clique
correction also at the exceptional prime 3. These proofs were added after v3.

## Triangular prism

The [prism proofs](prism/RESULTS.md) derive the contribution of the triangular
prism to each length-six sieve. They prove the placement count for every
oriented base edge, the exceptional cases, and the coefficients 3 and 27
starting with the labelled words. The rest of each sum is kept explicit.

## Hexagon weights

The [hexagon proofs](hexagon/RESULTS.md) start with the two counts of matrix
words. They check both weights for each of 47 graph representatives and
account for every nonempty subset of the nine diagonals exactly once. The
five-spoke wheel is evaluated with and without injectivity at all odd primes.
The other 46 terms remain in the sum. The prism is studied separately above.

## The two hexagon formulas

The [length-six proofs](sixwords/RESULTS.md) derive the reducible count
and the obstruction count from the labelled words for every odd prime.
SixWords.original includes the two exceptional primes. The proof uses
the prism and the wheel evaluations, sums the other 45 rows by [vertex
deletion and identification](sixsteps/RESULTS.md), and proves the normalization by ordered edges.
The length-seven and asymptotic questions are outside this comparison.

## Heptagon weights

The [length-seven proofs](heptagon/RESULTS.md) start from the two filters
on matrix words at any odd prime. They check both integer weights on 382
graphs using the 21 binary solutions and the labelled diagonal sets. Rotations
and reflections transport witnesses, and a permutation proof accounts for
all 16,383 nonempty sets exactly once. The two sums in HeptRows.counts still
contain graph counts. Their evaluation remains open.

## Four-clique elimination

The [next reduction](fourfree/RESULTS.md) checks all increasing quadruples
of vertices. For primes at least five, the determinant relation forces 195
of the 382 heptagon terms to vanish in both sums. SevenRest.from_words
retains 187 terms. At the exceptional prime three the counts are 182 and 0.
The remaining terms need further evaluation.

## Collecting the heptagon sums

For every prime at least five, [both counts of labelled words](reswords/RESULTS.md)
reduce to explicit polynomial terms and ten graph counts. The proof combines
all 187 retained rows. The [individual reduction steps](ressteps/RESULTS.md)
use vertex permutations, degree-two deletion and forced coincidences.
The ten counts still allow coincident vertices. Their conversion to the
injective counts in the paper and the final evaluation remain open.

## The injective heptagon table

For every odd prime, [the two original word counts](distinct/RESULTS.md)
equal the two published table expressions with injective graph counts.
The proof excludes coincidences modulo sign on ten graphs. It treats
the other two graphs by a four-clique argument for primes at least five.
At three it evaluates the tetrahedron and proves that larger graphs
have no injective maps. The evaluation of the remaining branch equations
and the unspecialized formal coefficient calculation are still open.

## Fixing the first edge

The [normalization proof and the four count formulas](fixededge/RESULTS.md)
apply to every odd prime. The graph terms count injective maps modulo sign
with the first directed edge fixed in the published placement order.
At primes at least five, the two heptagon counts reduce to eight graph
terms after using the tetrahedron, prism, wheel and the second graph
containing a four-clique. The full evaluation of those eight terms and
the unspecialized coefficient computation remain open.

## The thirty placement strings

The [placement proof](placing/RESULTS.md) starts with the ordered edge fixed
at the coordinate classes. It proves that the one- and two-parent rules
give each feasible class exactly once. For the twelve ordered graphs a
signed determinant test reduces 200 candidate strings to the 30 listed in
the certificate. Each term still tests the full vector configuration.
Its polynomial description and evaluation require further verification.

## From placements to polynomials

The [polynomial certificate](bridge/RESULTS.md) gives the full equations
and exclusion lists for each retained string, in graph order A to L.
A list of integers is a polynomial in ascending degree. The empty list
is zero. Each equation must vanish. In each forbidden group at least one
entry must be nonzero. A free parameter ranges over the field, and a
string without a free step uses the singleton input 0. The count identity
and the pointwise equivalence hold at every odd prime.

## The two heptagon formulas

[SevenWords.original](sevenwords/RESULTS.md) starts from the two labelled
word counts. It applies the graph table and the thirty branch systems,
then evaluates the equations and exclusions over the prime field. The
cases 3 and 5 use direct reductions. The formula for primes at least 7
includes the extra term at 7. The project includes the table derivation
in WordTables and the polynomial root counts in Valuations.

## Canonical graph codes

[Canonical.inventory](canonical/RESULTS.md) checks 667 codes, including
the 436 initial keys. The first entry is the number of vertices. Read the
second as a decimal string padded with zeros to the number of unordered
pairs. For each code the theorem proves minimality over every vertex order
sorted by ordinary degree and then parallel degree. It proves that the two
common-neighbour tests at minimum degree at least three leave exactly
the twelve listed symbols within this inventory.

## The six coefficient rows

[Coefficients.original](recursion/RESULTS.md) proves closure under all
recursive calls on the inventory and collects the weights for 436 graphs.
Each of the two sieves at each length gives a literal equality of sparse
integer polynomials. The twelve surviving graph counts can be assigned
independently. A witness for the normalization exists and every admissible
choice produces the same six rows for every recursion depth at least eight.

## Finite field products

[Extension.transfer](products/RESULTS.md) uses the actual product ring
with the binary field. It gives the common cut criterion, the normalized
sieves for lengths at least five, and the two length-five counts for
fields of characteristic at least seven. For lengths six and seven it
gives both counts in terms of the same graph inventories. The evaluations
of those sums over general finite fields require further work.

## Hexagons over finite fields

[FieldSix.original](fieldsix/RESULTS.md) evaluates the two length-six
counts above for any finite field of characteristic at least seven.
The wheel contributes zero. The prism contributes a term determined
by the quadratic character of minus seven in the given field.

## Cycles in a hub neighbourhood

[FieldCycles.original](cycles/RESULTS.md) partitions the neighbours
into additive cosets. Each coset is a cycle of length equal to the
characteristic. For each starting vertex exactly six sign lists of
length four close the walk, each with two steps in each direction.

## All six formulas over finite fields

[Corollary.original](fieldseven/RESULTS.md) gives the six counts for
every finite field of characteristic at least seven directly from the
labelled matrix words. The two length-seven counts distinguish the
field size from the characteristic, including in extensions of the
field with seven elements. The project also checks the two fixed
strings of row K and the root count for a general quadratic.

## Quadratics over fields of odd order

[OddOrder.original](oddorder/RESULTS.md) starts with an odd cardinality.
A translation of the full field list shows that two is nonzero.
Normalization by the leading coefficient then gives the discriminant
formula for the number of distinct roots, including a repeated root.

## Direct enumeration

[DirectTable.original](checks/RESULTS.md) covers lengths 5, 6 and 7 and all
odd primes through 23. Each row gives the binary total, odd total, odd
reducible count, obstruction count and joint irreducible count. Modes
0, 1 and 2 denote component scans, the additional combined scan and the
additional full word scan. The histogram equalities hold for every mask.
Numerical evaluation in Lean uses the closed counts after proving equality
with the scans. The separate executable enumeration uses the scans directly.

## Single cuts and two-step returns

[Single.original](single/RESULTS.md) counts cuts and returns in the full
labelled sample. The cyclic start and both gaps are arbitrary. At lengths
at least seven the errors in the probabilities are bounded by 120/p^2
and 24/p^2 respectively. The denominator is positive.
WalkSample.original relates each fixed initial edge to the sample and
identifies the actual vertices read along each walk. The bound on
arbitrary entries of the walk matrix starts at three steps.

## Return pairs and noncrossing cuts

[ReturnPairs.original](pairs/RESULTS.md) bounds the probability of a return
and any distinct residual cut or return by 272/p^2. The cyclic offsets
are measured from the first return. Noncrossing.original includes the
three-face count and a bound of 128/p^2, with common endpoints allowed.
Correction.original treats a residual cut of span three. Its probability
differs from 1/p by at most 176/p^2. The case of two crossing residual
cuts is outside these targets.

## All pairs after the return replacement

[TwoEntries.original](crossings/RESULTS.md) bounds the intersection
probability of any two distinct entries by 3032/p^2 for n at least seven.
The proof counts the four endpoint images by the positions of the unit
gaps, then treats each two-step return separately. The estimate applies
to every subset of the list, including the complete list.

## Replacement and total probability

[Replace.original and Intensity.original](lists/RESULTS.md) apply to
every set S of diagonals for n at least seven. Replacement preserves
the union on each word. The sum of the individual probabilities differs
from L(S)/p by at most 528 |S|/p^2. The comparison with a product in
Telescope.of_distant assumes the distant-window estimate. The exponential
approximation remains open in this project.

## Distant cuts and the finite product

[WindowLaw.original and Distant.product](windows/RESULTS.md) derive
the two-bridge weights and the finite product bound without any
independence assumption. For any set S of diagonals at n at least
seven, with m distinct endpoints, the error is at most
722955 m |S|/p^2. The passage to the exponential is separate.

## Uniform exponential avoidance

[AvoidLaw.original](exponential/RESULTS.md) bounds the absolute
difference between the avoidance probability and exp(-L(S)/p)
by 725019 m |S|/p^2 for every n at least seven and every family
S of diagonals. Here m counts distinct endpoints. The proof uses
the word counts above and Mathlib for real arithmetic.

## Binary first moment

[BitCost.original and BitCost.seven](binarymean/RESULTS.md) compute
the exact sum of L over binary solution words. The correction is
n times the number of solutions at length n minus three. The
heptagon convolution is 16 and the leading coefficient is 406.

## Binary colour frequencies

[BitMoments.original](spread/RESULTS.md) bounds the second
moments of 3Z and of 2n^2 - 3L by 28n^3 under the uniform
measure on binary solution words. BitSpread.tail proves the
prefix count for all 3 <= k <= n, including the wraparound edge.

## Binary averages

[AverageLaw.original](averages/RESULTS.md) proves the exact mean,
the bound 28 n^3 / 9 on the variance, and the error bound
28 n^3 / (9 p^2) for substituting the mean into exp(-L/p).
The input is the list of all binary solution words of length n
with n at least seven. The parameter p can be any positive real.

## Theorem 2

[UniformLaw.original and FixedLaw.original](uniform/RESULTS.md)
give the two probability estimates and both fixed-length leading
terms with explicit errors. SparseLaw.original gives the conditional
limit 1/3 along arbitrary sequences of odd primes and lengths
with n tending to infinity and n^2/p tending to zero.
The comparison starts at the original labelled word counts.

## Theorem 1 and the peak

[Regimes.finite and Regimes.distant](peak/RESULTS.md) give the
limiting obstruction fraction for all scales. PeakLaw.original
proves attainment for every odd prime and an explicit inverse
square root error bound starting at p >= 100. PeakLimit.original
gives the scaled length and conditional fraction for every
sequence of maximizers.

## Section 6 enumeration checks

[SectionSix.original](auditrows/RESULTS.md) treats all 11 binary
coefficients, including 1232 at length eight, and all 16 fixed-edge
walk tests. Each cut vector is indexed by the gap minus two and
applies at every admissible starting position. The return count
applies at every position, including the two that wrap around.
The Python enumeration is separate from this proof.
