# A quadratic witness for Sun's totient divisibility question

## Statement and scope

For every integer $m>6$ there exists an integer $n$ such that
$$
0<n<m^2,\qquad m+n\mid\varphi(m)\varphi(n).
$$
The question on [MathOverflow](https://mathoverflow.net/questions/303516) asks only for existence. The proof also classifies the positive inputs with no witness as $1,2,4,6$. It leaves open the separate question in [OEIS A248007](https://oeis.org/A248007) concerning eventual bounds by $m$ itself.

This is a guide to the formal proof. The declarations [`Sun303516.strong` and `Sun303516.main`](SunProof/Result.lean) give the two assertions with and without the quadratic bound. [`Sun303516.classification`](SunProof/Boundary.lean) treats the boundary. All numerical tests invoked by the proof have Lean proofs. The scripts used to search for the data are optional. See [credits and prior work](CREDITS.md) for attribution, including the earlier steps by other contributors.

The strategy is to suppose that every member of a short list of witness constructions fails. That failure imposes simultaneous restrictions on the prime factors of several related odd numbers. A sieve and a height estimate bound the relevant primes and their exponents. Two congruence arguments then reduce the remaining problem to a finite estimate for a set of odd primes.

## 1. Reduction and shifts

Call an input good if it has a witness in the indicated open interval. There are explicit witnesses for $7\le m\le42$. If $t$ is good and $p$ is a prime divisor of $t$, lift a witness $n$ for $t$ to $pn$ for $pt$ by using
$$
\varphi(pt)=p\varphi(t),\qquad \varphi(n)\mid\varphi(pn).
$$
For $pt>42$ the smaller argument $t$ must exceed $6$, since $p\le t$. Strong induction therefore leaves only squarefree $m>42$. See [Core](SunProof/Core.lean).

Suppose such an $m$ is bad. Set $F=\varphi(m)$. Each $c$ with $m<c\le m^2$ and $c\mid F\varphi(c-m)$ gives a witness. Several consequences follow.

* $2F\le m+2$. Otherwise $2F-m>2$ and its totient is even.
* If $m<4F$, then $4\nmid\varphi(4F-m)$.
* For $g\mid\gcd(m,F)$ put $T=\varphi(g)F$. Then $T\le m$. Otherwise take $c=T$, noting that $g\mid T-m$.

Here is the shift used repeatedly. Take $d\ge1$ and a prime $q$ such that $g,d,q$ are pairwise coprime,
$$
q\mid dm+T,\qquad d\mid(q-1)T.
$$
Then
$$
(q-1)T\le dm. \tag{1}
$$
Indeed, if $c=(q-1)T/d$ exceeds $m$, then $gq\mid c-m$ since $d(c-m)=qT-(dm+T)$. Therefore $\varphi(g)(q-1)\mid\varphi(c-m)$, which gives the divisibility needed for a witness. For the size condition, $gq\mid dm+T$ implies
$$
gc\le(m+T)T\le gm^2.
$$
For the last inequality use $T\le m$ if $g\ge2$. If $g=1$, then $T=F\le3m/5$ by $2F\le m+2$ and $m>42$. This proves (1) without giving up the quadratic bound.

## 2. Short chains and exclusion by square classes

A chain with parameters $(B,w,J)$ consists of coprime positive $x,y$ with $x$ odd, $2^w\mid y$, $J<w$, and
$$
Z_i=x+y/2^i,\quad p\mid Z_i\text{ prime}\ \Longrightarrow\ p\le B2^i
\quad(0\le i\le J).
$$
The low-range arguments are in [Ratio](SunProof/Ratio.lean), [EvenSmall](SunProof/EvenSmall.lean), [LowBase](SunProof/LowBase.lean) and [LowEven](SunProof/LowEven.lean). They imply that on writing $m=\delta u$, with $u$ odd and $\delta\in\{1,2\}$, the integer $v=F/\delta$ is divisible by $2^7$. When $7F\le m$, it is divisible by $2^{12}$. For this latter implication, an odd integer with at most twelve distinct prime factors has ratio to its totient strictly less than $7/2$, by comparison with the twelve smallest odd primes.

Apply (1) first with $g=1$ and $d=2^i$ after reducing the ratio $m/F$ to lowest terms. If $m<7F$, one obtains a chain $(7,7,5)$. If $7F\le m<8F$, one obtains a chain $(8,9,6)$. Both are impossible. See [Window](SunProof/Window.lean).

For each chain write $Z_i=s_i a_i^2$ with $s_i$ squarefree. The bound $B2^i$ makes the list of possible $s_i$ finite. Since odd squares are $1$ modulo $8$, the $s_i$ obey a congruence determined by the common $x$ and the divisibility of $y$ by $2^w$. For each auxiliary odd prime, the equations $2^iZ_i=2^ix+y$ restrict the possible square classes. The local tests include the case of vanishing residues. [Patterns](SunProof/Patterns.lean) proves necessary conditions for a genuine prefix, and [Enumerate](SunProof/Enumerate.lean) proves that the verified transitions preserve all genuine prefixes. See [Chain7](SunProof/Chain7.lean) and [Chain8](SunProof/Chain8.lean) for the certificates.

The only final prefix in each case has all $s_i=1$. To see why this cannot work, take $q\mid Z_0$, prime. Necessarily $q\in\{3,5,7\}$. Take $i=2,4,3$ respectively. Then $q\mid2^i-1$ but $q^2\nmid2^i-1$. Since $2^iZ_i=(2^i-1)x+Z_0$, the prime $q$ divides both squares $Z_i,Z_0$. Consequently $q^2\mid(2^i-1)x$, impossible as $\gcd(x,Z_0)=1$. This is [SquareFinal](SunProof/SquareFinal.lean). Thus
$$
8F\le m. \tag{2}
$$

## 3. Amplification by the odd common divisor

Now take
$$
g=\gcd(u,v),\qquad x=u/g,\qquad y=\varphi(g)v/g,\qquad S=\{p\text{ prime}:p\mid x\}.
$$
Write $k=|S|$ and $D=D(S)=\prod_{p\in S}p/(p-1)$. We have $m=\delta gx$, $T=\delta gy$ and $0<y\le x$. Squarefreeness gives $\gcd(x,g)=1$, and the definition of $g$ gives $\gcd(x,F)=1$. Thus $\gcd(x,y)=1$, and $S$ consists of odd primes with
$$
p\nmid q-1\quad(p,q\in S). \tag{3}
$$
The divisibility statements $2^{12}\mid y$ and $2^k\mid 2y$ follow from (2), oddness of $g$ and $2^k\mid\varphi(x)$. These facts are assembled by [Amplify](SunProof/Amplify.lean).

We have $\varphi(g)^2\varphi(x)=\delta gy$. The inequality $g\le\varphi(g)^2$ for odd squarefree $g$ gives $x\le 2Dy$. Every $q\mid g$, prime, satisfies $g(q-1)^2\le q\varphi(g)^2$, by applying the same inequality to $g/q$. Hence $(q-1)^2\le2Dq$, so $q<2D+2$.

It follows that a chain can be formed for every integer $B\ge2D+2$ whenever $2^w\mid y$ and $J<w$ in the ranges needed below. For a prime divisor of $Z_i$ not dividing $g$, use (1) with $d=2^i$. For primes dividing $g$ use the bound just proved. Moreover if $D<4$, the primes dividing $g$ are all less than 10, hence at most 7. As $x<8y$, this gives the forbidden chain $(8,9,6)$. Therefore
$$
D\ge4. \tag{4}
$$
See [Reduce](SunProof/Reduce.lean).


## 4. Counting primes subject to (3)

Here $S$ can be any finite set of odd primes satisfying (3). For $1\le z\le N$ and $S\subseteq[1,N]$, write
$$
g_S(p)=
\begin{cases}
2/(p-2)&p\in S,\\
1/(p-1)&p\notin S,
\end{cases}
\qquad
G_S(z)=\sum_{\substack{d\le z\\d\ {\rm squarefree}}}\prod_{p\mid d}g_S(p).
$$
Two estimates give a useful cancellation:
$$
|S\cap(z,N]|\,G_S(z)\le N+3z^2,\qquad
(\log z)^2 D(S)\le4(\log N+5)G_S(z). \tag{5}
$$

For the first inequality let $A=S\cap(z,N]$. All its elements avoid $0$ modulo every prime up to $z$, and also $1$ modulo those in $S$. The local character sum bound for one or two missing classes is iterated over the primes dividing $d$. The resulting frequencies are reduced fractions of denominator at most $z$, with circular spacing at least $1/z^2$. Writing $F_A(\xi)=\sum_{a\in A}e^{2\pi i a\xi}$, the lower bound for the sum of $|F_A|^2$ is $|A|^2G_S(z)$. A finite Fourier argument with a triangular weight gives the upper bound $|A|(N+3z^2)$. The zero-cardinality case is harmless. See [LocalSieve](SunProof/LocalSieve.lean), [GlobalSieve](SunProof/GlobalSieve.lean), [LargeSieve](SunProof/LargeSieve.lean) and [Count](SunProof/Count.lean).

For the second inequality put
$$
W(S,z)=\sum_{\substack{a\le z\\p\mid a\Rightarrow p\in S}}\frac{\log(z/a)}{a}
$$
where the condition is over primes $p$ and $a$ is positive. As primes are added to $S$, the ratio $W(S,z)/D(S)$ cannot increase. For $P$ the set of all primes up to $N$, one has $W(P,z)\ge(\log z)^2/2$ and $D(P)\le2(\log N+5)$. Finally bound $\log(z/a)$ by the harmonic sum up to $\lfloor z/a\rfloor$. Group the resulting pairs $(a,c)$ by the prime support of $ac$ and by the support of $a$ to get $W(S,z)\le G_S(z)$. See [Harmonic](SunProof/Harmonic.lean), [Mertens](SunProof/Mertens.lean) and [Weights](SunProof/Weights.lean).

Let $S_t=\{p\in S:\log p\le t\}$ and $k_t=|S_t|$. For $t\ge20$ choose $N=\lfloor e^t\rfloor$ and a positive integer $z$ with
$(t-5)/2\le\log z$ and $z\le e^{t/2}/10$. Apply (5) to $S_t$ and handle the small terms separately. [ExpCount](SunProof/ExpCount.lean) yields
$$
k_tD(S_t)e^{-t}\le 17(t+5)/(t-5)^2.
$$
The function $D(S_t)(1-k_te^{-t})$ has derivative $k_tD(S_t)e^{-t}$ between consecutive jumps and has no upward jump at a prime. Its value at $20$ is at most $25$. Compare with the primitive
$$
25+17\left(\log\frac{t-5}{15}+\frac{10}{15}-\frac{10}{t-5}\right)
$$
and add back the terminal term. This proves $D(S_t)\le37+17\log(t/15)$ in [Abel](SunProof/Abel.lean).

If $k\le e^{t-10}$, the omitted reciprocal sum is at most $ke^{-t}\le1/1000$. Therefore
$$
\frac{999}{1000}D(S)\le 37+17\log(t/15).
$$
For $D\ge140$ take $t=3D^2/10$. Now $\log(t/15)=\log392+2\log(D/140)$, and $\log392\le6$ and $\log u\le u-1$ make this last bound impossible. We obtain
$$
D\ge140 \quad\Longrightarrow\quad k>\exp(3D^2/10-10). \tag{6}
$$
The precise tail argument is in [Tail](SunProof/Tail.lean).

## 5. A height bound in the opposite direction

Return to the amplified chain with $B\ge2D+2$. The identity $3Z_1-Z_0=2Z_2$ gives a primitive triple. Indeed $\gcd(Z_0,Z_1)=1$, so $d=\gcd(3Z_1,Z_0)$ divides 3. Let
$$
a=3Z_1/d,\qquad a'=Z_0/d,\qquad C=2Z_2/d.
$$
Then $a-a'=C>0$, $\gcd(a,a')=1$, and $a,a',x+y\le12C$. The prime factors of $a,a'$ are at most $2B$, and those of $C$ are at most $4B$.

Let $L\ge28$ satisfy $\pi(2B)\le L$ and $4B\le12L$. The estimate proved in [HeightSum](SunProof/HeightSum.lean) and [Triple](SunProof/Triple.lean) is
$$
u=\log(2\log(12C))<G(L)=33L+L^2/50. \tag{7}
$$
Here are details of the numerical interface to the explicit $p$-adic theorem. Assume $u\ge G(L)$ and set
$$
d_L=7+L/150,\quad \alpha_L=2+L/1000,\quad
\beta_{L,u}=9+L/150+u/(40L),
$$
$$
R=(54+24L)\tfrac7{10}+d_L+L\alpha_L+(5+L)\beta_{L,u}.
$$
For $p\mid C$ delete $p$ from the list of primes at most $2B$. There are still at least two primes and at most $L$. Neither $a$ nor $a'$ is divisible by $p$, and their exponents are at most $e^u$. Apply the explicit estimate `AbcResearch.linear_padic_n_log_baker` to the difference of the two products. The coefficient comparisons in [HeightReal](SunProof/HeightReal.lean), [HeightCap](SunProof/HeightCap.lean), and [BakerUse](SunProof/BakerUse.lean) give $v_p(C)\le e^R$. Summing over the prime divisors of $C$ gives
$$
\log C\le12L e^R d_L,\qquad
2(\log12+12L e^R d_L)<e^u,
$$
contrary to the definition of $u$. This uses a [port of seven upstream Lean files](AbcResearch/SOURCE.md) and does not assume the abc conjecture.

Since $2^k\le x\le12C$, one has $k\le e^u$. If $D\ge140$, take $B=\lfloor2D\rfloor+3$ and $L=8D/7$. The elementary estimate $\pi(N)\le4N/15+7$ of [Wheel](SunProof/Wheel.lean) verifies the required prime-count bound. Now $G(L)\le3D^2/10-10$, contradicting (6). Hence $D<140$.


## 6. Congruent smooth numbers

For parameters $(P,b,E)$ the separation assertion is that two odd positive integers with all prime factors at most $P$ and all exponents at most $2^E$ must coincide if they are congruent modulo $2^{b+2}$. The two instances used in [High](SunProof/High.lean) are as follows.

| Phase | $B$ | $P=2B$ | $L$ | $E$ | $b$ | Dimension | Deduced bound |
|---|---:|---:|---:|---:|---:|---:|---|
| [Wide](SunProof/Wide/Certificate.lean) | 282 | 564 | 103 | 5240 | 655360 | 102 | $k<655364$ |
| [Middle](SunProof/Middle/Certificate.lean) | 48 | 96 | 28 | 1365 | 36864 | 23 | $k<36868$ |

In each row $G(L)\le E\log2$, so (7) bounds every prime exponent in $Z_0,Z_1$ by $2^E$. If $k\ge b+4$, then $2^{b+3}\mid y$ and $Z_0-Z_1=y/2$ is divisible by $2^{b+2}$. Separation gives $Z_0=Z_1$, impossible as $y>0$. This is the reusable implication [`Setup.limit`](SunProof/Box.lean).

The first row applies because $D<140$. To pass to the second, truncate the product at $e^{16}$. The truncated odd-prime product is at most $16+5$, and the reciprocal sum omitted is at most $655364/8000000$, since $e^{16}\ge8000000$. Thus $(1-655364/8000000)D\le21$ and $D<23$, allowing $B=48$.

### Verifying separation

For odd $v$ define the integer
$$
Q_s(v)=\frac{v^{2^{s+1}}-1}{2^{s+3}}.
$$
The recurrence $Q_{s+1}=Q_s+2^{s+2}Q_s^2$ follows by squaring. For $s+3\ge b$ the map is additive on products modulo $2^b$, is determined by $v\bmod 2^{b+2}$ and takes an odd value at $3$. All three assertions are elementary and formalized in [Dyadic](SunProof/Dyadic.lean).

For efficiency let $F=(2r)!$, $\nu=v_2(F)$, $N=b+\nu$, and choose $s_0$ with $s_0+3\le N\le r(s_0+3)$. The choices $(s_0,r,\nu)$ are $(509,1296,2589)$ and $(125,304,605)$ respectively. The algorithm first computes $q=Q_{s_0}(v)\bmod2^N$ by squaring and puts $T\equiv-2^{s_0+3}q\bmod2^N$. A finite binomial argument gives
$$
FQ_{s_0+N}(v)\equiv q\sum_{i=0}^{r-1}\frac{F}{i+1}T^i\pmod{2^N}.
$$
Every displayed coefficient is integral. Compute the right side by Horner's rule with increasing precision. Comparing against $F$ times a proposed residue and cancelling its exact 2-part verifies the residue modulo $2^b$. See [Binomial](SunProof/Binomial.lean), [Jump](SunProof/Jump.lean), [Horner](SunProof/Horner.lean) and [Eval](SunProof/Eval.lean).

List the $h$ odd primes $p_i\le P$ and put $z_i=Q_{s_0+N}(p_i)\bmod2^b$. The difference $w$ of the two exponent vectors satisfies $w\cdot z\equiv0\pmod{2^b}$ with $|w_i|\le2^E$. The certificate provides an integer matrix $A$ of size $h$ and a bound $K$ with the following verified properties.

* $Az\equiv0\pmod{2^b}$ and $|A_{ij}|\le K$.
* A supplied right inverse modulo 3 proves $\det A\ne0$.
* $h!\,2^E K^{h-1}<2^b$.

Replace any one row of $A$ by $w$. The new matrix still annihilates $z$ modulo $2^b$. Multiplying by its adjugate and using the odd coordinate belonging to the prime 3 shows that $2^b$ divides the new determinant. The third inequality gives absolute value strictly less than $2^b$. Thus each row replacement has determinant zero. Cramer's rule gives $w=0$. See [Lattice](SunProof/Lattice.lean), [Rows](SunProof/Rows.lean) and [Enforce](SunProof/Enforce.lean). Only the verified properties matter, regardless of how the matrix was found.

## 7. The finite estimate and conclusion

The remaining set $S$ satisfies (3) and $k<36868$. Let $W=2^{26}$ and define
$$
f(3)=30000000,\qquad
f(q)=\max(0,\lfloor W/(q-1)\rfloor-256)\quad(q\ne3,\ q\text{ odd prime}).
$$
Then $W\log(q/(q-1))\le f(q)+257$. For $q\ge2^{18}$ the weight is zero.

Record which of $3,5,7,11,13,17,19,23$ belong to $S$. Each included prime $p$ rules out candidates $q\equiv1\pmod p$. Compute the weights for $23<q<2^{18}$ in bins indexed by the subset of small primes dividing $q-1$. The preliminary divisor tests may retain some composites, which only increases the upper bound. [MaskReady](SunProof/MaskReady.lean) combines sixteen blocks of $2^{14}$ integers. The no-carry proof for the packed sums and the upper bound on the weight of any actual $S$ are in [Histogram](SunProof/Histogram.lean) and [MaskBound](SunProof/MaskBound.lean).

Testing the 256 possible masks gives
$$
W\log D\le\sum_{q\in S} f(q)+257k\le1.38W.
$$
Since $1.38<\log4$, this contradicts (4). Thus the assumed failure cannot occur. [Exclude](SunProof/Exclude.lean) connects the argument to the two separation results and [Result](SunProof/Result.lean) completes the induction.

Finally, $3$ and $5$ serve as witnesses for one another. For $m=1,2$ the product of totients is positive and less than $m+n$. For $m=4,6$ divisibility would imply $2\varphi(n)=m+n$ because the left side is positive and strictly less than twice the right side. Thus $n$ is even and $2\varphi(n)\le n$, a contradiction.
