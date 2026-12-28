# Supplementary arithmetic checks

> **This page is about v3.0.0 and its earlier versions, not about the current proof.** The recommended proof is v4.0.0. Start with the [README](../../README.md). Use the commands on this page in a clone of the [tag v3.0.0](https://github.com/rasmushjulskov/erdos-matching-conjecture/tree/v3.0.0).

The [main reproduction path](../../VERIFYING.md) runs the Lean verifier directly. These checks cover separate parts of the [paper](FiniteMatching.pdf). They are useful for inspecting the arithmetic and comparing it with the moment formulas. Run the commands from the repository root with Python assertions enabled.

## Source-only checks

```bash
export PYTHONDONTWRITEBYTECODE=1
./notes/chord/exact/run.sh basic
python3 -B -S notes/chord/direct/run.py 4 3 0 medium
python3 -B -S notes/selector/entropy.py
./tools/build.sh
./tools/emc test
```

The basic mode includes the paper tables, domain lists for both ranges of $k$, the independent three-row calculation of Appendix A and scalar comparisons. The entropy computation tests an earlier estimate. The last two commands require a C++17 compiler.

With `python-flint==0.9.0` installed, `python3 -B notes/chord/identities/run.py` compares all 35 systems using formal parameters. This covers the 30 systems in the direct test and the five systems for the high region. The [comparison](identities/run.py) has ten corruption tests. Run `python3 -B notes/chord/identities/contract.py` for the separate nine-block identity in Appendix E and 80 tamper tests for each of the five evaluation rules. It checks a different set of properties from the [kernel proof for the moment rows](../../src/Erdos1020General/MomentSetup.lean).

## Original seven-region inventory and three-row calculation

Use the two [original ZIPs](../../meta/verification-assets.json) for these checks. Set `assets` to the absolute directory holding both archives. These commands unpack them into a new temporary directory after verifying sizes and digests. Allow roughly 2 GB for the extracted data.

```bash
set -euo pipefail
main="$assets/finite-matching-witnesses.zip"
three="$assets/finite-matching-three.zip"
python3 -B -S scripts/check_release.py --original "$main" "$three"
raw=$(mktemp -d)
python3 -B -S -m zipfile -e "$main" "$raw"
python3 -B -S -m zipfile -e "$three" "$raw"
root="$raw/finite-matching"
python3 -B -S notes/chord/exact/record.py "$root/witnesses"
python3 -B -S notes/chord/exact/tri_step.py integer "$root/triples"
./notes/chord/exact/run.sh all "$root/witnesses"
```

The last command checks the 6,383 entries for $k\ge4$. For a single group use `./notes/chord/exact/run.sh four "$root/witnesses/four"`, or replace both occurrences of `four` with `bulk` or `star`. The 488 three-row entries are checked separately in the preceding command. For a second arithmetic method with `python-flint` installed, use

```bash
python3 -B notes/chord/exact/tri_step.py flint "$root/triples"
python3 -B notes/chord/inventory.py all "$root/witnesses/four" \
  "$root/witnesses/bulk" "$root/witnesses/star"
```

The [earlier replay transcript](../spectra/chord-replayed.txt) predates the defensive $k\ge5$ check in `bounds.py` and `exact/limits.py`. The [three-row record](../spectra/chord-tri.txt) lists the separate checks for $k=3$. The [original split tarballs](../../meta/witness-assets.json) also provide the 6,383 entries at $k\ge4$. The [eight-shard workflow](../../.github/workflows/ci-witnesses.yml) uses their pinned tag by default. These checks share the model used to generate the inequalities.

The first search used 906 unmarked varying-row lines. The saved cover uses 873, reducing the original 6,416 count to 6,383. For the direct six-region check subtract 781 high entries from the latter and add 459 three-row entries. See the [actual keys](../spectra/chord-roster.txt).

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
harmonic, in 28,509 rational comparisons for $3\le r\le36$ and $1\le d\le r$.
It runs as part of the standard-library basic check.

## Optional search from source

The search uses Python 3.12 with python-flint 0.9.0,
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
enclosure code with the search. Its independence from the optimizer
does not check the derivation of those formulas. For checks against
literal sets see [the rational comparison](audit_exact.py) and
[the three-row audit](../slice-exchange/audit3.py).

## Rebuild the reading materials

The paper needs Tectonic or a LaTeX installation with the packages listed in [main.tex](paper/main.tex). The guide uses Pandoc, Tectonic and `pdfinfo`. The scripts put the PDFs in `build/manuscript/`. PDF timestamps may differ.

```bash
./notes/chord/paper/build.sh
python3 -B notes/chord/paper/build_guide.py
```

To build the optional source-only archive in a clean clone use `python3 -B -S notes/chord/bundle.py --out "$raw"`. It includes the files listed in the [source manifest](../../meta/sources.sha256) and the manifest itself. To archive a freshly generated set of witnesses use `--witnesses build/replay` and a separate output directory. New factors or subdivisions require their own checks and digests.
