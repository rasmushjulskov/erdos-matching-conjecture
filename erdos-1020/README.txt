The certificates of "Two deletions and the Erdős matching conjecture"

This archive checks the two finite calculations in the paper. Use Python
3.12 or newer. From the folder that holds the ZIP file run

    python3 -I -S erdos-1020.zip

Nothing has to be installed or unpacked, and no network is used. You can
also unzip the archive and run python3 -I -S on its folder. Add --exact at
the end to print each margin as a fraction. The program uses one core and
takes about 23 minutes on a laptop.

It first checks the scalar comparisons on 356 boxes, and that the
rectangles cover all integer pairs m >= 2, r >= 3 in each of three cases.
Then it checks 229 polynomial inequalities in exact integer arithmetic.
The last line of a successful run is

    Covered all three cases with 229 rectangles, minimum margin 0.00785499

Only the sign of a margin matters. The rest of the proof is in the paper.
The Lean proof is separate and does not use this program.

    __main__.py      runs all checks
    code/            the whole program
    certificates/    the 229 certificates, zlib-compressed JSON
    cover.txt        the list of rectangles
    ARITHMETIC.md    how the program computes

A comment in code/squares.py names FIXED.md, and one in code/scalars.py
names Section 4. They mean earlier notes. In the paper these are the
section on scores and square tests with its appendix, and the section on
the scalar bounds.

Paper and Lean proof:
https://github.com/rasmushjulskov/erdos-matching-conjecture
Code under MIT, certificates and text under CC BY 4.0.
