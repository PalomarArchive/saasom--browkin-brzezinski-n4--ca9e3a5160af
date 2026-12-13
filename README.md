# The sharp four-term Browkin–Brzeziński inequality

For primitive nonzero integers $a_0,a_1,a_2,a_3$ with sum zero and no
vanishing nonempty proper subsum, put

$$
H(a)=\log\max_i |a_i|,\qquad
P(a)=\log\operatorname{rad}\!\left(\prod_i |a_i|\right).
$$

Here primitive means that the gcd of all four entries is one. Each prime
counts once in the radical. All logarithms are natural.

**The limsup of $H/P$ as $H$ tends to infinity is three.** Every slope
strictly above three works with a uniform additive constant. At three
itself the excess $H-3P$ is unbounded above. No further exceptional
hypersurface is excluded.

[The statements](BrowkinN4Challenge.lean) and [the proofs](BrowkinN4Solution.lean)
use the namespace `BrowkinBrzezinskiN4`. The four declarations share the prefix
`browkin_brzezinski_four_`.

| Suffix | Assertion |
| --- | --- |
| `upper` | For every real $\eta>0$ some real $C_\eta$ gives $H\le(3+\eta)P+C_\eta$ for all admissible tuples. |
| `lower` | For every real $\eta>0$ and $M$ some admissible tuple has $H>M$ and $H>(3-\eta)P$. |
| `slope_three_unbounded` | For every real $M$ some admissible tuple has $H-3P>M$. |
| `exact_limsup` | Three is the greatest lower bound of the slopes $c$ admitting a real $C$ with $H\le cP+C$ uniformly. |

## Why the slope formulation gives the limsup

The family below gives unbounded heights. Bounded height leaves only finitely
many integer tuples. Also $P>0$ here, since four entries of absolute value one
summing to zero would have a cancelling pair. The upper bound at slope four
forces $P\to\infty$ as $H\to\infty$. Thus every affine bound gives the same
upper bound on the limiting quotient after division by $P$. Conversely, a
slope strictly larger than the limsup works beyond some height, and a single
additive constant covers the finite remainder. This identifies the
formalized infimum with the limsup.

In Lean the proof directly excludes every $c<3$. Put $\eta=(3-c)/2$.
If $H\le cP+C$, the lower witnesses satisfy $\eta P<C$ and hence
$H\le 3C/\eta+C$, contradicting their unbounded height. The upper theorem
supplies slopes arbitrarily close to three from above.

## Eliminating the exceptional curves

We use the proved
[minimum exceptional locus theorem](OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean)
of OpenAI's Lean development. Its
[upper clause](OAI/NumberTheory/Vojta/Unbounded/Four/ExceptionalLocus.lean)
bounds projective height for $c>1$ away from a union of curves.
On the normalization of a curve let $m$ denote the plane degree, $g$ the
genus and $r$ the number of places where the four orders are not all equal.
Write $\chi=2g-2+r$. The union includes precisely the loci selected by
$g\in\{0,1\}$ and $m\ge c\chi$. We show that when $c>3$ every point
in this union has a vanishing proper subsum.

* [Vector fields](BrowkinN4/Velocity.lean). In genus one the imported
  nowhere-vanishing vector field suffices. In genus zero choose a function
  $t$ with one simple pole $O$. For $\delta t=1$, both $\delta$ and
  $t^2\delta$ preserve all local rings by induction on the pole filtration.
  The second field is nonvanishing at $O$. In both genera we obtain a global
  derivative with divisor $E$ of degree $2-2g$. A function killed by this
  derivative has no pole and is constant.
* [Wronskian](BrowkinN4/Wronskian.lean). In the affine chart
  $(1,x,y,z)$ with $z=-1-x-y$, put
  $W=\delta x\,\delta^2 y-\delta y\,\delta^2 x$.
  Replacing $\delta$ by $h\delta$ multiplies $W$ by $h^3$.
  At each place rescale to a nonvanishing regular derivative and multiply
  by a uniformizer at a mark. For this local derivative $D$, each
  $Df/f$ and $D^2 f/f$ is regular. The three cyclic pairs of $x,y,z$
  have the same determinant. The sum relation also allows omitting the
  constant coordinate. Omitting a coordinate of minimum order gives
  $A\le\operatorname{div}(W)-\operatorname{div}(xyz)+3(B-E)$
  for the line divisor $A$ and reduced mark divisor $B$, provided $W\ne0$.
  Taking degrees yields $0<m\le3\chi$, impossible in the selected union.
* [Lines](BrowkinN4/Lines.lean). If $W=0$, either $x$ is constant or
  $\delta y/\delta x$ is constant. The resulting affine relation gives
  $m=1$. The numerical test then gives $r\le2$. The line divisor is a
  single point. Every nonconstant coordinate has a zero at the other mark,
  so evaluating the sum there shows that the constant coordinates sum to
  zero. They include the first coordinate and form a proper subset.
  At an original point all entries are nonzero, so this subset and its
  complement must each be a pair.
* [Integer descent](BrowkinN4/Upper.lean). Divide by the first entry,
  preserving all subsum tests, and evaluate in the bottom intermediate
  field, isomorphic to the rationals. Height and radical are unchanged by
  scaling. Mathlib computes the height of the primitive representative.
  [The finite-place calculation](BrowkinN4/Primes.lean) identifies each prime
  ideal with its positive prime generator. Primitivity gives a unit entry
  at every prime, so unequal valuations occur exactly at primes dividing
  the product. Each contributes $\log p$. The fixed field cost at parameter
  one is absorbed in $C_\eta$. The proof supplies no algorithm for this constant.

## Sharpness and failure at the endpoint

[The elementary proof](BrowkinN4/Lower.lean) uses

$$
(t^3,-(t-1)^3,-3t(t-1),-1),\qquad t=2^k.
$$

For $k\ge1$ the cubic identity gives sum zero. Only the first entry is
positive, and the last forces primitivity. Take $k=2\cdot3^j$.
Starting from $4=1+3$, cubing gives inductively
$t=1+3^{j+1}d$ with $d$ a positive integer. The radical divides $6d$,
so $H-3P\ge3\log(t/(6d))>3\log(3^j/6)$.
This proves unbounded excess. Since $P\ge0$, taking the excess above
$\max(0,M)$ gives the lower theorem for every positive tolerance.

## Reproduction and provenance

The package pins Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. With those dependencies available, run

```sh
lake --wfail build
lake build BrowkinN4Challenge
lake --wfail build BrowkinN4Compare
printf 'import BrowkinN4Audit\nrun_meta BrowkinN4Audit.fullAudit\n' | lake env lean -DwarningAsError=true --stdin
lake comparator
```

The challenge is a separate Mathlib-only statement fixture. Its four
intentional proof placeholders produce warnings only in the fixture build.
The default build checks the solution and audit. The comparison reads the
compiled challenge as data and checks the four types and four definition
bodies. The full audit runs outside module visibility to include private
proofs. Each endpoint uses exactly `propext`, `Classical.choice` and
`Quot.sound`. The final command requires Lake's supported sandbox environment.

The [vendored sources](THIRD_PARTY_NOTICES.md) consist of the 850-module
import closure of `OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception`.
Recursive declaration traversal reaches 737 OAI modules from the upper
bound and the same number from the infimum. It reaches zero from either
lower result, even though all four wrappers share a solution module.

The problem and classical lower bound are due to J. Browkin and
J. Brzeziński, [*Some remarks on the abc-conjecture*](https://www.jstor.org/stable/2153551), Mathematics of
Computation 62 (1994), 931–939. See [formalization.yaml](formalization.yaml)
for mathematical sources and automation disclosure. This is a source-based
formalization. No priority claim is made.
