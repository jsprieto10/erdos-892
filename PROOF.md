# Rounding fractional primitive sets at every cutoff

Juan Sebastian Prieto · 22 December 2026 · AI-generated research manuscript for external review

**Priority correction — 23 December 2026.** Both results below predate this manuscript. See [z0lw/erdos-892-chain-rounding, *Simultaneous rounding on the divisibility order*](https://github.com/z0lw/erdos-892-chain-rounding/tree/f695aef00526a6a08693d5c720477a4b4eab90f7). The Lean declarations dated 13 December 2026 are [PrimitiveGrowth.simultaneous_expand](https://github.com/z0lw/erdos-892-chain-rounding/blob/a0fe9a9f2fa4f08f2911d3948caa46e6f7a69cc8/lean/Erdos892/Simultaneous.lean#L56-L71), giving Theorem 2 here on setting $K=1$, and [PrimitiveGrowth.uniform_rounding](https://github.com/z0lw/erdos-892-chain-rounding/blob/4cd6f46785fb2b9c415e6f8c6a44bdd13b121e6f/lean/Erdos892/UniformRounding.lean#L37-L67), giving the sufficiency direction of Theorem 1 after reindexing from zero and using the chain-weight equivalence below. Necessity follows from indicators. The [review of T4ZK37](https://erdosproblemaday.com/submission/t4zk37) identified this omission. We withdraw the novelty claim. The earlier formalization does not certify the argument in this manuscript.

## 1. Question and result

Write $A(x)=|A\cap[1,x]|$. A set of positive integers is primitive if no two distinct members divide one another. The first question in [Erdős 892](https://www.erdosproblems.com/892) asks for a necessary and sufficient condition on strictly increasing positive integers $b_i$ for the existence of an increasing primitive sequence with $`a_i\ll b_i`$ for every $i\ge1$. See [Erdős, Sárközy and Szemerédi, pp. 37–38](https://users.renyi.hu/~p_erdos/1970-09.pdf#page=3) and [Erdős, 1980, p. 101](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=13).

Here is a **linear programming criterion**. For some positive integer $D$, for every $h\ge1$, set $N=D b_h$ and require feasibility of the following real linear inequalities on $[1,N]$:

```math
0\le u_m\le v_m\le1,\qquad v_m\le u_l\quad(m\mid l,\ m\lt l),\qquad \sum_{m\le D b_i}(v_m-u_m)\ge i\quad(1\le i\le h).\qquad\text{(1)}
```

This uses $2N$ variables and $O(N\log(2N))$ inequalities, with no integrality constraints. One can even require the order inequalities only for prime ratios. The test is uniform over finite prefixes; it is not a finite stopping rule for infinite sequences. Size is measured in the largest cutoff, **not** its bit length.

**Theorem 1.** Condition (1) is necessary and sufficient. Moreover there is an absolute $C$ such that a successful $D$ gives $`a_i\le CD b_i`$ simultaneously.

The main result behind this criterion is a general rounding principle. Say $f:\mathbb N_{>0}\to[0,1]$ is fractional primitive if its sum on every finite strict divisibility chain is at most one.

**Theorem 2.** For every fractional primitive $f$ there is a primitive set $A$ with

$$A(Cx)\ge \sum_{n\le x} f(n)\qquad(x\ge1),\qquad\text{(2)}$$

where $C$ is absolute. In particular no lower bound on the relative density of the demanded counts is needed.

For (1), the increments $`v_m-u_m`$ are fractional primitive. Conversely, given such weights, set $v_m$ to the largest sum on a chain ending at $m$, and $`u_m=v_m-f(m)`$. This works also on a subposet with finitely many predecessors at each element. Necessity in Theorem 1 follows by using the indicator of the given sequence. For sufficiency take solutions of (1) along $h\to\infty$ and pass to a coordinatewise convergent subsequence by diagonal extraction. Each inequality has finite support. Apply (2) to the limiting increments and list the resulting set increasingly.

**Why dilation matters.** Even integer prefix demands can have a fractional solution without an integral one at the same cutoffs. At $3,5,7,9,11,13,15$ require counts $1,2,3,4,5,6,7$. Average the indicators of $`\{4,6,7,9,10,11,13,15\}`$ and $`\{2,3,5,7,11,13\}`$, both primitive. This works fractionally. A primitive witness through 15 would have to include 2 or 3 since 1 rules out all other points. If it contains 2 it has at most 2 and the seven odd numbers from 3 through 15, with at least one deletion from each of $`\{3,9\},\{5,15\}`$. If it contains 3 but not 2 its candidates are $3,4,5,7,8,10,11,13,14$, with deletions needed in $`\{4,8\},\{5,10\},\{7,14\}`$. Either way at most six survive. This also excludes the universal constant $C=1$ in (2), by extending the weights by zero.

**Prior work.** [The tracker](https://erdosproblemaday.com/report/892) discusses smooth sequences and [CGandGameEngineLearner](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7834) gives a general finite counting criterion by inclusion–exclusion and compactness. We do not claim the first iff test. [OpenAI Codex for Cinna Davis's project](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-primitive-sequence/transport.md) gives a transport test and rounding for prescribed positive densities. [Phal and Gemini](https://github.com/shubhamphal/erdos-892/blob/60f362be1754a361c2bca8d6663a366afc58a92b/paper/erdos_892.pdf) solve the gcd case and use prime tags to merge squarefree families. The earlier [linear-programming paper](https://github.com/z0lw/erdos-892-chain-rounding/blob/f695aef00526a6a08693d5c720477a4b4eab90f7/paper/main.pdf) already gives (2) and a linear criterion for general growth. Its potential variables correspond to $`f_m=v_m-u_m`$ and $`z_m=v_m`$ in (1). The [elementary paper](https://github.com/z0lw/erdos-892-chain-rounding/blob/f695aef00526a6a08693d5c720477a4b4eab90f7/paper/elementary.pdf) also uses groups of nearby primes, averages and a decreasing threshold. No originality claim is made for this approach. In particular, the least feasible dilation for the fractional prefix tests approximates the least feasible integer dilation for actual primitive sets within an absolute factor, uniformly in the length of a finite input list. For this finite version just extend the increments by zero. Sections 7–8 explain the relation to the other two questions and include proofs for completeness.

## 2. Merging countably many primitive sets

Throughout write $L(x)=1+\log x$ for $x\ge1$. Constants below are absolute once a sufficiently large absolute starting index $J$ has been fixed. We use the prime number theorem and Mertens' reciprocal-prime estimate $\sum_{p\le y}1/p=\log\log y+O(1)$ (in fixed power intervals one may also use the prime number theorem and partial summation).

**Merging lemma.** Suppose $M_i$ are primitive sets, possibly overlapping, with real costs $w_i\ge1$ satisfying

```math
\sum_i L(w_i)^2/w_i\le K\lt \infty.
```

All pairs $(i,m)$ with $m\in M_i$ can be injected into a single primitive set, sending $(i,m)$ to an integer at most $`C_K w_i m`$.

Choose a set $S$ of primes with $S(x)\asymp x/L(x)^2$ for large $x$ and $`\sum_{p\in S}1/p\lt 1/8`$. Take $\lfloor 2^k/k^2\rfloor$ primes from each sufficiently late dyadic interval $[2^k,2^{k+1})$, possible by the prime number theorem. For the number $H(x)$ of integers up to $x$ supported on $S$, including 1, we have

$$H(x)\le 1+S(x)+\sum_{p\in S,\ p\le\sqrt x}H(x/p)\ll x/L(x)^2.$$

Indeed each composite has a smallest factor at most $\sqrt x$. In induction on dyadic ranges a bound with constant $B$ contributes at most $`4B\sum_{p\in S}1/p\lt B/2`$ to the new constant, since $L(x/p)\ge L(x)/2$. Enlarge $B$ for the first terms.

There are at most $O(Kx/L(x)^2)$ pairs $(i,s)$ with $s$ supported on $S$ and $w_i s\le x$, by summing $H(x/w_i)$ and using $`L(x)\le L(w_i)L(x/w_i)`$. As $C/L(C)^2\to\infty$, there are enough primes of $S$ up to $C_K x$ for every $x\ge1$. Ordering pairs by cost therefore gives distinct labels $q_{i,s}\in S$ of size at most $`C_K w_i s`$. Factor $m=s r$ with $s$ its entire $S$-part. Output $q_{i,s}r$. Divisibility of outputs forces the same label, hence the same $i,s$ and comparable members of $M_i$, necessarily identical. This proves the lemma, including for nonsquarefree inputs.

## 3. Removing exceptional factors

Put $Y_k=\exp(1.1^k)$ and use bands $`[Y_k,Y_{k+1})`$ for integers $k\ge J$. Thus $`Y_{k+1}=Y_k^{1.1}`$. Intersect each band with the dyadic intervals $[P,2P)$, $P$ a power of two. Partition each intersection into disjoint half-open intervals of length at most $\sqrt P$ using at most $2\sqrt P+2$ intervals. The primes in one such interval form a bin. A bin is good if it has at least $P^{1/4}$ primes.

Let $\mathcal D$ be the multiplicative semigroup, including 1, generated by:

1. primes below $Y_J$ and primes in bins that are not good;
2. products of two primes from the same bin, allowing equality;
3. products of $k^2$ primes in band $k$, allowing repetitions, for any $k\ge J$.

Then

```math
\sum_{d\in\mathcal D} L(d)^2/d\lt \infty.\qquad\text{(3)}
```

For (1) the count of bad primes in one dyadic interval is $O(P^{3/4})$, since for large $J$ it meets at most two bands. For (2) there are $O(P^{3/2})$ pairs with product at least $P^2$. The corresponding weighted sums converge by dyadic summation. In (3) the reciprocal mass of individual primes in the band is absolutely bounded by Mertens. The total reciprocal weight of products with exactly $k^2$ prime factors there, counted once per integer, is at most

```math
2^{-k^2}\prod_{Y_k\le p\lt Y_{k+1}}(1-2/p)^{-1}\ll 2^{-k^2}.
```

Their $L$ is $O(k^2 1.1^k)$. Thus the distinct generators $g$ have $`\sum L(g)^2/g\lt \infty`$. To pass to products, take out finitely many generators so all remaining $`L(g)^2/g\lt 1/2`$. Use $L(ab)\le L(a)L(b)$ and the convergent product of geometric series for the remaining ones; each of the finitely many removed generators has $`\sum_{a\ge0} L(g^a)^2/g^a\lt \infty`$. Overcounting different factorizations is harmless.

Factor each input integer $n=d m$ deterministically by removing generators in any fixed order while possible. Then $d\in\mathcal D$ and $m$ is regular: all primes occur in good bins, at most one prime per bin counting multiplicities, and fewer than $k^2$ primes in each band. For fixed $d$ let $f_d(m)=f(dm)$ if this is its assigned factorization, and zero otherwise. Each $f_d$ is fractional primitive, by multiplication by $d$. Each original weight is charged just once. The merging lemma will pay for the index $d$ via (3).

## 4. Marking the last gap

Fix $d$ and a regular $m>1$. In the increasing prime list of $m$, call a prime in band $k$ a restart if it is first or the preceding prime is at most $k^{100}$. Let $p$ in band $j$ be the **last** restart and let $`P\le p\lt 2P`$ be its dyadic interval. Write $m=a p b$ in prime order. All prime factors of $a$ are at most $j^{100}$; all factors of $b$ are at least $Y_j$. Every later prime in band $k$ has predecessor greater than $k^{100}$.

For fixed $j,P$ put $Y=Y_j$. We construct a set of $N_0$ distinct markers $z$ satisfying

```math
P/j^6\le z\lt 2P/j^6,\quad j^{100}\lt q\lt Y\text{ for every prime }q\mid z,\quad \Omega(z)=12,\qquad\text{(4)}
```

with $N_0\ge 16R$ and $N_0\ge Y^{1/2}$, where $R$ counts primes in $[P,2P)\cap[Y,Y^{1.1})$ and $\Omega$ counts prime factors with multiplicity. Distinct dyadic $P$ give disjoint marker ranges at the same $j$.

Take $t$ to be a product of ten primes in $(j^{100},Y^{0.001}]$ and one prime in $[Y^{0.25},Y^{0.27}]$. Then $Y^{0.25}\le t\le Y^{0.28}$ and $\sum_t 1/t\gg j^{10}$: the first prime range has reciprocal mass $\gg j$ by Mertens, ordered products overcount by at most $10!$, and the other range has reciprocal mass bounded below by the prime number theorem. Choose a further prime $q$ in $[P/(j^6t),2P/(j^6t))$. Since $`Y/2\lt P\le Y^{1.1}`$, this interval lies in $(Y^{0.6},Y^{0.9})$ for large $J$. Each product $z=tq$ identifies $q$ as its largest prime. The prime number theorem gives

```math
N_0\gg \frac{P}{j^6\log Y}\sum_t\frac1t\gg j^4 P/\log Y,
```

which suffices as $R\ll P/\log Y$. This surplus pays for keeping the different $j$ separate in the final merger.

## 5. A grid lemma

For positive integers $N_i$ and positive reals $c_i$, let independent $X_i$, $0\le i\le s$, be uniform on the grids $`\{0,h_i,\ldots,(N_i-1)h_i\}`$ with $`h_i=c_i/N_i`$, $c_0=2$, and $`\sum_{i=1}^s c_i\le1/4`$. Suppose $`\sum_{i=1}^s h_{i-1}/c_i\le1/2`$. For any interval $I\subseteq[1/2,3/2]$ (either half-open convention),

```math
\Pr\left(\sum_{i=0}^s X_i\in I\right)\ge \tfrac14 (|I|-h_s)_+.\qquad\text{(5)}
```

In fact after step $i$ the bound holds on $`[\sum_{l=1}^i c_l,2]`$ with coefficient $`\frac12\prod_{l=1}^i(1-h_{l-1}/c_l)`$ and mesh $h_i$. Step zero is direct counting. Before adding grid $i$, instead add a continuous uniform variable on $[0,c_i]$. At $x$ in the new range the convolution has density equal almost everywhere to the preceding probability of $[x-c_i,x]$ divided by $c_i$. The induction hypothesis gives the new coefficient. Rounding the added variable down to its grid loses at most $h_i$ from the left end of the test interval. This proves the induction, and the product is at least $`1-\sum h_{i-1}/c_i`$.

## 6. Deterministic rounding of every shape

Fix $d,j,P$ with $R>0$. A shape $s=(a,\mathcal B)$ records the exact prefix $a$ and the set of occupied bins of $b$, **not** the value of $p$ or the labels of the suffix primes. Use only shapes of assigned inputs. Order shapes by divisibility on $a$ and inclusion on $\mathcal B$. Set

```math
F(s)=\frac{1}{R\prod_{B\in\mathcal B}|B|}\sum_{p',\,(q_B)} f_d\left(a p'\prod_{B\in\mathcal B}q_B\right)\mathbf1_{\text{assigned to this }j,P,s}.
```

Here $p'$ runs over the $R$ primes in the band and dyadic interval, and independently $q_B$ runs over the primes of bin $B$. The indicator is zero if the proposed factorization, including the distinguished $p'$, is not the actual one. In particular no illegal ordering of primes earns weight. Along any chain couple the choices by keeping $p'$ and all shared bin labels fixed. The resulting integers form a **strict** chain even before applying the indicators. Averaging proves that $F$ has chain sums at most one. Thus there are intervals $`[u_s,v_s)\subseteq[0,1]`$ of lengths $F(s)$ with $`v_s\le u_{s'}`$ whenever $`s\lt s'`$, by the maximum-chain construction of §1.

Number the markers in (4) from 0 and each bin's primes from 0 in increasing order. For a marker $z$ with index $l_0$ and suffix choices of indices $l_B$, select the integer

```math
y=a z\prod_{B\in\mathcal B}q_B\quad\text{if}\quad T=\tfrac32-2l_0/N_0-\sum_{B\in\mathcal B} k(B)^{-6}l_B/|B|\ \in [u_s,v_s),\qquad\text{(6)}
```

where $k(B)$ denotes the band. All choices in (6) are allowed, not just those occurring on input.

**Primitivity.** For fixed $d,j$ combine the outputs over *all* $P$ into $M_{d,j}$. Their factors in $(j^{100},Y_j)$ are exactly the marker. Divisibility forces equal markers because they have equal $\Omega$, and hence equal $P$. It then forces comparable prefixes and nested suffix bins, with shared labels equal. If shapes coincide so do the outputs and all choices. Otherwise the threshold $T$ cannot increase, while the intervals are ordered from left to right. The half-open convention forbids selecting both. Thus there are no duplicate outputs or proper divisibilities.

**How many are selected?** Put the suffix bins in increasing order after grid 0, the marker. Use §5 with $`c_i=k(B_i)^{-6}`$ and $`N_i=|B_i|`$ for $i>0$. The total of these $c_i$ is at most $`\sum_{k\ge J} k^{-4}\lt 1/4`$. For the predecessor prime $`p_*`$ in an actual representative of this shape, the preceding grid has size at least $`p_*^{1/5}`$, using the good-bin bound or $`N_0\ge Y_j^{1/2}`$. As $`p_*>k(B_i)^{100}`$, the ratio $`h_{i-1}/c_i\le2 k(B_i)^{-14}`$. These sum to at most $`2\sum_{k\ge J} k^{-12}\lt 1/2`$. Let $h$ be the last mesh, also when there is only the marker grid. Apply (5) to the reflection of $`[u_s,v_s)`$ about $3/4$. If $F(s)\ge2h$, the count selected is at least

```math
N_0\left(\prod_{B\in\mathcal B}|B|\right) F(s)/8\ \ge R\left(\prod_{B\in\mathcal B}|B|\right)F(s).
```

This covers the full weight of that shape. For **each** actual input $m$ of this shape, every output has $j^6 y\ll m$. Indeed (4) costs a factor at most two after scaling, and a change of prime in a bin costs a ratio at most $1+P_B^{-1/2}$, where $P_B$ is its dyadic lower endpoint. The total log distortion from suffix bins is at most $`\sum_{k\ge J}k^2\sqrt{2/Y_k}\lt \infty`$. Thus if any input of the shape is below a cutoff, all outputs fit after a fixed dilation and payment of $j^6$.

**Remainders.** For fixed $d$, the discarded shapes with $`F(s)\lt 2h`$ and some input $m\le x$ have total weight $O(x/L(x))$. To see this, every expanded choice of $p'$ and suffix labels in the average gives $m'=a p'\prod q_B\ll x$ by the same distortion bound. If $k$ is the last band (including the distinguished prime), then $h\ll Y_k^{-1/5}$, while $\log m'\ll k^2 1.1^k$ by regularity of a representative and the distortion bound. Hence $h\ll L(m')^{-4}$. A given $m'$ occurs at most $\Omega(m')$ times: specifying its distinguished prime determines $j,P$ and the split of the remaining factors into prefix ($\le j^{100}$) and suffix ($\ge Y_j$), hence the shape and labels. The discarded weight is bounded by the sum over the indicated shapes of $R(\prod_{B\in\mathcal B}|B|)F(s)$, hence by twice the sum of their last meshes over all expanded tuples with multiplicity. Consequently the total discarded weight is at most

$$\sum_{m'\ll x} O\big(L(m')^{-4} \Omega(m')\big)\ll x/L(x),$$

by splitting at $\sqrt x$ (enlarge the constant for small $x$). Include $m=1$ in this error.

One additional primitive family, the primes, supplies at least this many elements up to $C' x$ for some absolute $C'$ by the prime number theorem. Use a separate such family for each $d$. Merge these families of cost $d$ and the $M_{d,j}$ of cost $d j^6$ by §2. By submultiplicativity of $L$ the cost sum is at most $`(\sum_d L(d)^2/d)(1+\sum_{j\ge J} L(j^6)^2/j^6)`$, an absolute constant by (3). Applying the bounds for each $d\le x$ at cutoff $x/d$ proves (2) with a single absolute dilation, independent of $f$ and $x$. ∎

## 7. Transport form and the prescribed peaks

Equivalently, for some $D$ and every finite nonnegative list $`\lambda_1,\ldots,\lambda_h`$, put $`\mu(m)=\sum_{i:m\le Db_i}\lambda_i`$ for $1\le m\le Db_h$. From the total mass $\sum_m\mu(m)$ subtract the maximum mass transportable from $\mu$ to itself along **proper** divisibility pairs, with each row and column bounded by the corresponding mass. The test is that the remainder be at least $`\sum_i i\lambda_i`$.

Indeed the maximum weighted mass of a primitive set equals this remainder, as in [Davis's transport argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-primitive-sequence/transport.md). Max-flow min-cut gives $\max_U(\mu(U)-\mu(D^+(U)))$, where $D^+$ denotes strict multiples in the finite interval. The set $U\setminus D^+(U)$ is primitive. Conversely take $U$ to be a primitive set and all its multiples to get its mass. The same maximum holds for fractional primitive sets by thresholding the intervals of §1 with a common uniform point. Separation of the compact convex set of achievable prefix vectors from the orthant of demands gives the test: any separating functional bounded below on that orthant has nonnegative coefficients.

The last question of #892 asks about $`A(X_i)\gg X_i`$ with $`X_i=2^{n_i}`$, strictly increasing positive integer exponents. A criterion due to Davis is positive infimum of the same remainder for $D=1$ with $`b_i=X_i`$ and $`\lambda_i=w_i/X_i`$ over all finite probability vectors $w$. Necessity is immediate. For sufficiency separation and compactness as above supply fractional weights with prefix mass $\ge\delta X_i$ for fixed $\delta>0$. We give the short fixed-cutoff step separately, as the dilation in (2) alone would not suffice.

Take $B$ fixed with $`2^{-B-1}\lt \delta/16`$. Choose the eligible primes precisely in $(2^s,2^{s^2}]$, with $s$ sufficiently large, and use the original fractional weights $f$ before thresholding. Set $Z=\sum_{p,a}1/(2^a p)=O(s^2)$ for $0\le a\le B$ and $`g(m)=\mathbf1_{m\text{ odd}}\sum_{p,a}f(2^a p m)/(2^a p Z)`$. This is fractional primitive. By Mertens and periodicity the proportion of integers avoiding these primes is eventually below $\delta/8$ for fixed large $s$. After excluding these integers and multiples of $2^{B+1}$, at least $\delta X_i/2$ of the original mass has a representation $2^a p m$ with $m$ odd for large cutoffs. Pick one per integer. Sorting by $l=\lfloor\log_2(2^a p)\rfloor$ shows

```math
\sum_{l=s}^{s^2+B}2^l\sum_{m\le X_i/2^l}g(m)\ge\delta X_i/(4Z).
```

Hence for some $Y=X_i/2^l$ the mass through $Y$ is at least $2\eta Y$, with $\eta=\delta/(8Z(s^2+B))$. Keep $g\ge\eta$, giving at least $\eta Y$ odd integers and height at most $\lfloor1/\eta\rfloor$. Fix $\lfloor1/\eta\rfloor$ distinct primes in $(2^{s-1},2^s)$, possible since $1/\eta=O_\delta(s^4)$. Remove their multiples at cost at most $`2^{1-s}Y/\eta\lt \eta Y/2`$. Multiply each remaining integer by the prime indexed by its longest chain length ending there. Outputs are odd, primitive, and those from $[1,Y]$ lie below $X_i$. Hence the count is at least $\eta 2^{-s^2-B-1} X_i$ for all sufficiently late cutoffs. Adjoin 2 for the finitely many early cutoffs. If an exponent 0 were allowed, the resulting cutoff 1 would be impossible for an infinite primitive set. This proves the asserted criterion, following the proof by Codex for Cinna Davis's project.

## 8. The gcd subquestion (after Phal and Gemini)

The historical convention on [pp. 41–42](https://users.renyi.hu/~p_erdos/1970-09.pdf#page=7) forbids the gcd of two incomparable members from being a member. The answer is yes, already proved by [Phal and Gemini](https://github.com/shubhamphal/erdos-892). Here is their linear-algebra compression with the merging lemma of §2 in place of their explicit tag bounds.

Factor each $b=d m$ where $d$ contains the entire prime powers of exponent at least two, and $m$ is squarefree. Such $d$ satisfy $`\sum_d L(d)^2/d\lt \infty`$, since each is $u^2 v^3$. For fixed $d$ the resulting set of $m$ inherits the gcd hypothesis. Partition by rank $r$ (longest strict chain ending there, counting steps from zero). Each rank is primitive. For a finite prefix write one rank as $`x_1\lt \cdots\lt x_t`$.

On each suffix $`x_i,\ldots,x_t`$ form over $\mathbb F_2$ the greedy basis of the vectors $`v_i(u)=(\mathbf1_{u\mid x_l})_{l\ge i}`$ in increasing order of $u$, using all divisors of the full rank. The basis indices are divisor-closed: if $u=ab$ is retained, an expression for $v_i(a)$ in earlier vectors would, after coordinatewise multiplication by $v_i(b)$, express $v_i(u)$ in earlier vectors, since $a,b$ are coprime and $`\mathrm{lcm}(c,b)\le cb\lt ab`$ for $`c\lt a`$. Zero vectors may be ignored. Restriction to the next suffix can only delete basis indices. Exactly one $w_i$ disappears, since the $x_l$ themselves give unit vectors. Thus $`w_i\nmid w_j`$ for $`i\lt j`$ by divisor closure on the suffix starting at $j$.

For a chain $`c_0\mid\cdots\mid c_r=x_i`$ of strict steps let $D_l$ be the primes of $`c_{l+1}/c_l`$. Sum the vectors for $`u=c_0\prod_l\prod_{p\in S_l}p`$ over all **proper** subsets $`S_l\subsetneq D_l`$. The coordinate at $x_i$ is one since each factor counts $2^{|D_l|}-1$ choices. For another member $x$ of this rank divisible by $c_0$, take the first step with $c_{l+1}\nmid x$. Its intersection with $D_l$ is proper but nonempty, since otherwise $`\gcd(x,c_{l+1})=c_l`$ with incomparable inputs (a distinct member of rank $r$ cannot divide $`c_{l+1}\mid x_i`$). The number of choices on that block is even. Members not divisible by $c_0$ contribute zero. Thus this gives the unit vector at $x_i$, using only $u\le x_i/2^r$. Its expansion must use the disappearing index, since it restricts to zero but the other basis vectors stay independent on the next suffix. Greedy expansion of each vector uses only indices up to its own, so $`w_i\le x_i/2^r`$.

Group by $`e=\lfloor\log_2(x_i/w_i)\rfloor\ge r`$. Within a group a later $w_j$ cannot properly divide $w_i$, since then $`x_j\lt 2^{e+1}w_j\le2^e w_i\le x_i`$. Therefore the $w_i$ form primitive sets per $(d,r,e)$, with costs $d2^e$. Their cost sum in §2 is uniformly bounded since $r\le e$. Merge and sort to dominate each finite prefix with a universal constant, then take a diagonal subsequence (each output coordinate has finitely many options). This answers the gcd case without claiming a new solution of it. ∎
