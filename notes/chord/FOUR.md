# Starting the moment induction at four rows

The four-row chord also follows from the same argument as the general
step. This avoids the large certificate of an earlier independent four-row
certificate. Here the three-row chord is needed,
and we induct on rank starting with the graph case.

Put $k=4$, $m=3$, $x=1/3$, $y=1/r$, $r\ge3$. Assume LS at
$(3,r),(3,r-1),(4,r-1)$. Use the notation of [SYSTEM](SYSTEM.md).
We verify the initial bounds and changes needed for these parameters.
All finite scalar comparisons below are in [four_scalar.py](four_scalar.py).

## Away from the clique

The explicit formula $B=b(3,r)=(4r-2)/(9r-4)$ gives
$3/7\le B<4/9$. Also $.39<b\le27/64$ and $\delta=B-b>.021$.
Indeed, for $r\ge20$ use $b\ge D(4,20)$,
$B\ge b(3,20)$ and $b\le27/64$ as in [CLIQUE](../selector/CLIQUE.md).
Check $3\le r<20$ directly. Write $a_0=37/64$ and $A_0=5/9$.

The two restrictions and (4) of CLIQUE are unchanged. In particular
$B\ge x$, $\rho\alpha/A=x/(1-x)\le1$, and the second disjoint
multiplier is at most $x^2$. If $h\le z=.264$, the left side of
(4) minus the right side is at least
$$
 (1-y/3)\frac43 A_0^2(1-z/a_0)-a_0(1-a_0)+
 ((3-y)A_0-(4/9-.39))\,.021+(3/7)^2y a_0(1-z).
$$
It is positive at $y=0,1/3$ and affine in $y$. Thus $h>.264$ and
$e<.61$ for a pair of chord score other than the clique.

The [shadow argument in FIRST](../boundary/FIRST.md) also works
with four rows. It gives $e\ge yE$ and, by LS$(3,r)$ on the
complement of each selected upper set, the required bound on
the mean of the lower layer there.

By (1) of FIRST, with $c_0=32 A_0^2/27$ and $m_0=8 A_0\cdot .021/3$,
$$
 b^2v\ge c_0(z/.61)e+m_0(1-e)-1/36>.0075x+.11 e.
$$
Here $1-e=h/a>z/.61$. In particular $v>.001$. No fourth moment
argument or uniform estimate for small $x$ is needed here.

## The selector estimate

Take $t=r-1$, $\beta=b(3,t)\in[3/7,4/9)$, and write $K,L$ for
the two operators in [GAP](../selector/GAP.md). We use the weaker
centred norm bound $\|3K+L/2\|\le 1$. For the linear block there
put $w=h^2-1\le4/5$ and $l^2\le1$, using the local notation of GAP.
The squared Frobenius norm is
$$
 (1-\beta)^2w+\frac{1}{4(1+w)}+
 l^2(1/4+\beta(1-\beta)w)
 \le (4/7)^2(4/5)+1/4+9/20<1.
$$
On degree two and above, the three upper bounds on $9Q_a^2$ at
$a=t+1,t,t-1$ may be taken to be $27/10,1,1$. Indeed the first
is at most $(1+1/t)/((1-1/(3t))(1-2/(3t)))$. The other two
are at most one by decreasing rank. The outer product calculation
of GAP gives $3^4\|K\|^2\le(2\cdot27/10+1)\cdot3/9<9/4$ on
these degrees. Add the norm $1/2$ for the nested term.
On constants with mean zero the norm is $1/2$.

Let $\pi=(1-\beta)u_0+\beta u_1$. For the first moment in GAP §1
use $C=\max(v_0\max(D,1/3),v_1F)$ since $D(3,2)<1/3$.
For the second moment use the stated $J$. The three scalar signs in
GAP §3 hold with $a'=7/6$, $o=1/3$ and endpoint $1/25$ for $\pi$.
Check $2\le t\le13$ individually. For $t\ge14$ use
$$
 \beta\in[b(3,14),4/9],\quad D\le4/9,\quad F\le F(3,14),
 \quad E\in[27/64,F(4,15)],\quad 0\le1/t\le1/14.
$$
Hence $\pi>1/25$ unless the pair is the star. Also
$W=(1-E)u_0+E u_1\ge\min(1,(1-E)/(1-\beta))\pi>1/30$,
since $(1-F(4,3))/(1-3/7)>5/6$. This replaces the entropy estimate.

## Certificate changes

Use [SYSTEM](SYSTEM.md) without a change of regions and
[MARKED](MARKED.md) with exactly three changes. Impose $\pi\ge1/25$,
$W\ge1/30$, and use $x^2$ in place of $9x^2/16$ in the selector
matrix. The three closed intervals cover this range. All point and
conditional estimates continue to apply. In particular $B\ge r/N$,
$D\ge8/27$, $E\ge27/64$, and $T_1\ge(27/64)(6/7)>1/4$.

For [the absolute bounds](CHECK.md) take $C_0=5/2$, $V_0=9/4$.
Here $f\le4/3$, so $|c_i|\le(4/3)\cdot.61/.39<5/2$.
The quantity $fv$ is at most $(4/3)/(4\cdot.39^2)<(5/4)V_0$,
as required by the moment estimates. The centred norm of $U$ is
at most $1/(2\cdot.39)$ and $|u|\le 3(4/9-.39)/.39$, giving
$\|U\|_2<2$. The remaining bounds are unchanged.

Run `nice -n 15 .venv/bin/python -u notes/chord/four_row.py all`
with the single-thread environment of [bulk.sh](bulk.sh). The
finite and univariate tests use the same sum-of-squares verification.

The [first complete check](../spectra/chord-four.txt) passed 147
individual signs and 266 pieces with varying rank. Independent
reconstruction of the integer intervals found exact coverage of all
ranks at least 24 in every region. This proves the four-row step from
the three smaller chords. Starting from rank two, induction proves
LS$(4,r)$, with only the clique and star at equality.
