# Reproducing the finite checks

All commands below start in the repository root. Optional raw factors
and logs belong in an ignored `build/` directory.

## Check using only the Python standard library

The [alternate reader](exact/verify.py) needs Python 3.12 and no
installed packages. The driver passes `-S` to Python. It reads the
untrusted factors, reconstructs the region and its inequalities, and
checks the signs and parameter coverage. Use the root of the three
directories of raw factors for `all`, or the appropriate subdirectory
for one part. The short check `basic` uses only the source archive.

```sh
./notes/chord/exact/run.sh basic
./notes/chord/exact/run.sh all witnesses
./notes/chord/exact/run.sh four witnesses/four
./notes/chord/exact/run.sh bulk witnesses/bulk
./notes/chord/exact/run.sh star witnesses/star
```

In a source regeneration with `OUT="$PWD/build/replay"`, use
`build/replay` in place of `witnesses`. To inspect a single candidate
pass its full path to `python3 -S notes/chord/exact/check.py`.

The basic mode rebuilds the three-row certificate from rational
weights and verifies the scalar comparisons. The full mode uses a
separate implementation of parameter enclosure by integer polynomial
arithmetic, integer Gram products, convolution, absolute monomial
bounds and coverage. Appendix C of the [paper](FiniteMatching.pdf)
explains each operation. The reader shares the moment formulas and
their sparse representation with the generators. Checking that a
family obeys those formulas is a separate mathematical step.

## Check the archived domains

The [replay transcript](../spectra/chord-replayed.txt) records both
solver-free arithmetic checks at the pre-guard baseline (prior to commit
`936c2d0` adding the defensive $k\ge5$ guard in `bounds.py` and
`exact/limits.py`); post-guard re-verification on the exact release checkers
runs in `.github/workflows/ci-witnesses.yml`. The integer reader verified the
413, 3,271 and 2,699 pieces of the three parts separately. The python-flint
reader verified the extracted archive in one run. The two sets of
witness files agree byte for byte with the pinned record.

The [saved record](exact/cover.txt) contains 6,383 file digests and
their exact headers. Its archive uses 873 pieces for the unmarked
varying-row lines. The first run used 906. This is the only change
to the counts. To check a copy of the witness set against the record,
use the first command below. The second command rederives every
literal in seven Lean modules from the record alone.

```sh
python3 -S notes/chord/exact/record.py witnesses
python3 -S notes/chord/exact/domains.py
```

[CertAtlas](../../src/Erdos1020General/CertAtlas.lean) checks the finite
and unbounded parameter ranges of this particular witness set.
It uses cross-multiplication on one-dimensional strips, including the
infinite tail starting at each last denominator. On the corner each
rectangle is obtained by splitting a parent rectangle, starting with
the whole square. The reconstruction finds the cuts from the headers
alone. The kernel checks that sufficiency on all pieces implies
sufficiency at every integer parameter pair.
[CertRegions](../../src/Erdos1020General/CertRegions.lean) includes
the seven scalar regions and the improved corner lower bound on the
first projection. The signs of the individual files still require
one of the arithmetic verifiers. Regenerated witnesses can have
different subdivisions, so their signs and coverage should be checked
by the full verifier directly.

## Compare the matrix entries with actual sets

Run `nice -n 15 .venv/bin/python -u notes/chord/direct/run.py` for a
test of every emitted entry, including each conditional Gram matrix.
The [direct calculation](direct/run.py) enumerates actual upper sets,
every deletion, the full disjoint averaging matrix and all mark
counts. It constructs the boundary form by summing over unordered
pairs, and the expenses of individual labels by counting failures.
It then compares the results with the sparse rows used by the integer
reader. The auxiliary absolute-value constraints are checked against
their individual column bounds. For one example without installing
packages use `python3 -S notes/chord/direct/run.py 4 3 0 medium`.

The inputs comprise stars and fractional test cases with insertion,
shiftedness and the desired score. The latter need not obey the
partition restriction. The comparison tests identities, including
the different constants for the infinite ranges evaluated on a small
input. It does not assert feasibility in those parameter regions.

For the separate three-row base, run
`nice -n 15 .venv/bin/python -u notes/slice-exchange/placements3.py`.
This [test](../slice-exchange/placements3.py) enumerates the three
ordered base sets and the two ordered spares. For each of twelve
families at ranks three and four, it projects onto the kernel of the
actual deletion matrix, computes the pair norms from all cells, and
solves the full Laplacian systems to evaluate the eight exchange
forms. It checks all 41 forms of Appendix A and uses the oracle in
`tools/emc_exact.py` for the admissible lower family. The
[transcript](../spectra/chord-placements.txt) records 1,139,040
placements, counted separately for each test family.
The [one-slot test](exact/added_slot.py) also reconstructs the Gram
matrices from intersection sizes using the formula for a single
harmonic, in 25,585 rational comparisons for $3\le d\le r\le36$.
It runs as part of the standard-library basic check.

## Starting from source

The development environment has Python 3.12.8 with python-flint 0.9.0,
NumPy 2.5.5, SciPy 1.18.1 and Clarabel 0.11.1. The small literal
boundary audit also uses a C++17 compiler. A fresh local environment
can be prepared with

```sh
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -r notes/chord/requirements.txt
./notes/chord/replay.sh all
```

The driver accepts `basic`, `four`, `bulk` and `star` individually.
It limits numerical libraries to one thread and runs expensive checks
at low priority. The first line gives the absolute output directory.
Use an absolute path in the environment variable `PYTHON` to override
the default interpreter. Keep assertions enabled.

* The basic checks include the three-row certificate, the exact scalar
  comparisons in the proofs and audits on literal set families. These
  also exercise rejection of invalid witness files.
* The four-row run has seven regions on each finite rank, then seven
  unbounded lines in the reciprocal rank.
* The remaining two runs use four regions and three marked subregions,
  respectively. Each covers a grid, both sets of unbounded lines and
  the two-dimensional corner. [The coverage audit](check_cover.py)
  reads the exact rational endpoints from each transcript and checks
  the union independently of the subdivision procedure.

The mathematical proof uses the existence of successful certificates.
The times, signs of failed trials, number of subdivisions and numerical
solver status have no bearing on the proof. A successful leaf must pass
the sign test in [CHECK](CHECK.md). Every integer parameter pair must
be covered in every relevant region.

## Keeping the witnesses for a separate checker

To write the full factors, use an empty output directory. Reserve several
gigabytes. Keeping factors is optional. The following command generates
them and checks them in a separate process.

```sh
SAVE=1 OUT="$PWD/build/replay" ./notes/chord/replay.sh all
```

With `CHECK=0` the generation still verifies each sign and runs the
transcript coverage audit. To run the separate verifier later use

```sh
nice -n 15 .venv/bin/python -u notes/chord/inventory.py all \
    build/replay/four build/replay/bulk build/replay/star
```

For just one part, replace `all` by the part name and give only its
directory. To inspect one witness run [standalone.py](standalone.py)
with the file path. The verifier needs only Python and python-flint.
It reconstructs the region and its inequalities, checks each sign,
and infers the covered sets solely from the parameters. It discards the
numerical search, subdivision histories and printed margins. Its integer
coverage check orders denominator ranges consecutively and checks every
vertical slab of the rectangle arrangement.

Each file begins with the ASCII token `chord1` and a space-separated
list of parameters followed by a newline. A point has a region and the
integers $k,r$. A line has a region, variable, other index, centre,
radius, verified fraction, factor degree and Taylor order. A rectangle
has a region, two endpoints per axis, factor degree and Taylor order.
The rest is a flat array of little-endian binary64 values used only as
hints. First come the equality multipliers and the scalar square roots,
one polynomial per row. Each matrix block then supplies one full square
matrix per factor monomial in row-major order. Monomials are ordered
by total degree and then by decreasing first exponent. Sizes are
determined from the inequalities. Nonfinite values and inconsistent
file lengths are rejected.

At points the reader evaluates all scalar expressions at binomial
parameters over the rationals. It computes the integer Gram products
with the same denominator as [integer.py](integer.py). The scalar
residual and its absolute error cost are rational. For lines it rescales
the verified fraction to the unit interval before applying the integer
polynomial test. Rectangles use the same integer test in two variables.
The reader evaluates Taylor enclosures with Arb at 160 bits. Rounding
any of the proposed factors differently is permitted because an
arbitrary Gram product is positive semidefinite.

This second calculation shares the moment formulas and Taylor
enclosure code with the first. Its independence from the optimizer
does not check the derivation of those formulas. For checks against
literal sets see [the rational comparison](audit_exact.py) and
[the three-row audit](../slice-exchange/audit3.py).

## Lean scope

With the repository's Lean dependencies in place, run

```sh
./notes/chord/replay.sh lean
```

The graph base, combinatorial selector, trimming and endpoint exclusions
are unconditional. [SelectorAverage](../../src/Erdos1020General/SelectorAverage.lean)
checks the exact miss probabilities and bounds their weighted sum under
the smaller two-layer inequality. [ChordStep](../../src/Erdos1020General/ChordStep.lean)
reduces the matching theorem to two exclusions, for three rows and in
the induction from four rows. [GraphRigidity](../../src/Erdos1020General/GraphRigidity.lean)
also proves the equality classification for graphs. Its theorem
`all_ranks` reduces the classification at larger ranks to the two
exclusions and the classification of the first upper layer on the
equality line. [ThreeRigidity](../../src/Erdos1020General/ThreeRigidity.lean)
reduces the three-row classification to four allowed score patterns.
The spectral modules from [ChordBand](../../src/Erdos1020General/ChordBand.lean)
to [ChordJoint](../../src/Erdos1020General/ChordJoint.lean) establish the
four matrix tests and mixed-layer norm bounds. These reuse the finite
filtration and projection lemmas of [wispiANt](https://github.com/wispiANt/lean-proofs/tree/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three).
The twelve required upstream files are unchanged and are packaged
with their [license](../../src/EMC/LICENSE) and
[source manifest](../../src/EMC/origin.json). Building requires the
Mathlib tactic bundle, Chebyshev and Kruskal–Katona. The modules
[ChordUpper](../../src/Erdos1020General/ChordUpper.lean) and
[ChordExtend](../../src/Erdos1020General/ChordExtend.lean) prove the
pointwise and conditional inequalities off an accepted row, assuming
the smaller chord. This includes the sign of the boundary matrices.
[ChordFirstIdentity](../../src/Erdos1020General/ChordFirstIdentity.lean)
checks the boundary projection identity.
[ChordConclusion](../../src/Erdos1020General/ChordConclusion.lean) unifies
the matching and equality hypotheses.
[CertConclusion](../../src/Erdos1020General/CertConclusion.lean)
verifies the general sum-of-squares test with exact column collection,
coefficient error bounds and the optional replacement of a variable
by its lower bound. The specific higher-rank moment calculation and
the three-row certificate remain outside Lean.

## Assemble local review copies

Run the following to generate the compact review copy, or to package
an existing checked witness directory separately. The second command
requires all three successful solver-free inventory logs produced by
`replay.sh` with `SAVE=1`.

```sh
nice -n 15 python3 -S notes/chord/bundle.py
nice -n 15 python3 -S notes/chord/bundle.py --witnesses build/replay
```

The archives in `build/packet` include separate SHA-256 manifests.
The [review instructions](PACKET.md) go at the top of the source
archive. The archives contain no optimizer installation or Lean build
cache.
