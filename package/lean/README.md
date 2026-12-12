# Lean verification of density one, gaps and exact frequencies

For the density result see [Join.lean](Join.lean). `Grid.Density.denseInterval` proves attainability through M−C(2m,m+⌊m/128⌋+1) for every m=n−1≥2³⁰. `Grid.Density.densityOne` proves that for every natural D, eventually D·h(n)≤M(n). The proof works for n≥2³⁰+32768D+1. For D>0 this bounds the missing share strictly below 1/D. Neither theorem takes an unproved geometric assumption. [Decay.lean](Decay.lean) proves the additional exponential bound 2^⌊m/24576⌋·h≤M and the same bound with h replaced by M+1−g. Sections 6 and 9 of the [paper](../../density.pdf) explain the density argument and its formal scope.

For the earlier first-gap bound, start with [Audit.lean](Audit.lean), theorem `Grid.mainResult`. For every natural n ≥ 1028 it provides a least missing path count g satisfying

    4^n ≤ g · 2^(2064 + 512 (⌊log₂ n⌋ + 1) (⌊log₂ n⌋ + 13))
    g ≤ supportSize n ≤ 4^n.

Here ⌊log₂ n⌋ is Lean's `Nat.log2`. The exponent is O((log n)²). The proof constructs the entire initial interval, including zero. No data files, assumptions about usable components, external solver results or finite spot checks are needed.

For the number of missing values h, start with [Holes.lean](Holes.lean) and [Scarcity.lean](Scarcity.lean). For every 0 ≤ d ≤ m = n−1 on a nonempty board,

    h ≥ C(m,d) − 2^(d(d+1)).

[Counts.lean](Counts.lean) checks the meaning against explicit path lists and gives the example h(100) ≥ 2,715,800. The bound grows faster than any polynomial with a suitable choice of d.

For exact board frequencies, [Frequencies.lean](Frequencies.lean) and [Eight.lean](Eight.lean) together give the following table for every n≥3. Here M is the open-board maximum.

| Path count | Number of labelled boards |
| --- | ---: |
| M | 1 |
| M−1 | 2 |
| M−2 | 1 |
| M−j for 3≤j<n | 0 |
| M−n | 8 |

## Recheck

Use [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) with its bundled standard library. The provided lean-toolchain file pins the version for elan. There is no dependency on Mathlib, Lake builds, remote caches or source downloads once the compiler is installed. From this directory run

```sh
./check.sh
```

The script uses a fresh temporary module directory, builds one module at a time and removes the temporary files on exit. It treats warnings as errors and checks the exact output of `#print axioms` for 59 results. The [recorded run](verification.txt) reports only the standard foundations propext, Classical.choice and Quot.sound, or a subset. No placeholder proofs, user-supplied axioms or native evaluation axioms are used. The Linux binary archive used here was lean-4.19.0-linux.tar.zst, SHA-256 6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe.

## What was proved

1. [Grid.lean](Grid.lean) defines an actual Boolean mask and a path tally on n columns by n rows. The left coordinate is the column. An open cell receives the left and upper tallies, with one unit entering the origin. A closed cell receives zero. This is the standard recursive definition of right/down path counts. Only indices below n matter. [Words.lean](Words.lean) independently enumerates right/down words by their last move. It proves that the list contains no duplicates and its length agrees with any valid tally. A run of column transitions produces such a mask by opening the positive entries. Zero entries may always be closed. The upper and lower runs can be joined across a separating row.
2. [Digits.lean](Digits.lean) verifies the five-column operation 1024x+a, including a=0. [Pascal.lean](Pascal.lean) derives central coefficient estimates directly from the open-rectangle recurrence P. [Blocks.lean](Blocks.lean) proves the placement and arithmetic of one large block, including the final vertical channel, join, output column and the two initially blank columns beneath the top supply.
3. [Packing.lean](Packing.lean) proves that the natural-number minimum permits precisely the feasible positive sizes. A zero result means no positive size exists, including when a signed bound is negative. It proves mixed-radix coverage, padding to the bottom right and the cost of each block.
4. [Bound.lean](Bound.lean) controls the number of steps by tracking groups of 512. Its `fullInterval` realizes each k with k·2^E(n) < 4^n. [Gap.lean](Gap.lean) proves existence of a first gap and bounds it from both sides. It counts distinct attainable values using a finite sum of indicators. The upper bound holds for any mask, including those with closed endpoints.
5. `Grid.rate` proves the integer squeeze 2^((2D−1)n) ≤ g^D ≤ 2^(2Dn) for every positive integer D and every n ≥ 2^(2(D+32)). With the support bounds this gives the same squeeze for the number of distinct attainable counts. `Grid.inverse` proves the lower and upper side bounds for K with at least 2^32 base-four digits. In the upper bound the additive overhead is quadratic in the binary logarithm of the digit count. [Audit.lean](Audit.lean) combines the bounds, proves uniqueness and checks the n=2056 regression.

## Counting missing values

* [Loss.lean](Loss.lean) propagates the deficit from a blocked cell through the recurrence. It proves a lower bound even in the presence of other blockers. The coefficient C(m,d) is defined by Pascal recursion as P(m−d,d) for d≤m. The proof of `awayFromCorners` uses Pascal induction in place of the paper's subset injection.
* [Holes.lean](Holes.lean) lists all masks obtained by varying the two corner triangles and opening the rest. The theorem `upperTail` covers every attainable count k with M−k<C(m,d). A list with repetitions suffices. The proof of `missingBound` charges each distinct attainable count in this interval to one entry and erases it. Natural subtraction clips a negative lower bound at zero.
* [Scarcity.lean](Scarcity.lean) proves `explicitHoles` with L=⌊log₂ n⌋ and d=L−⌊log₂ L⌋−3 positive. It yields h ≥ 2^(d(d+1)). For every integer D>0, `holesRate` proves h^D ≥ 2^((D−1)(L+1)²) when L ≥ 2^(2(2D+32)). The threshold is sufficient, with no claim of optimality. The theorem `superPolynomial` quantifies over every natural p and gives a threshold beyond which h>n^p.
* [Counts.lean](Counts.lean) proves that the open board attains the maximum and every board is bounded by it. For n>0, `holesMeaning` proves that h is the length of a duplicate-free list containing exactly the integers in [0,M] that no mask can realize by right/down routes. This list is specified using classical logic. Checking the proof does not enumerate all boards.

## Checking exact multiplicities

* [Corners.lean](Corners.lean) defines a labelled board as a Boolean function on two finite indices. Its count is the length of the right/down route list. `boardEquivalence` relates this to the original attainability predicate. `onlyPairs` reduces losses below n to two corner bits. `pairCount` checks the exact loss, and `pairUnique` checks when boards coincide.
* [Frequencies.lean](Frequencies.lean) defines `HasFrequency n k r` by a list of r distinct boards containing exactly the boards with count k. `frequencyUnique` proves that such a certificate determines a unique r. `zeroFrequency` identifies empty lists with unattainable counts. `exactTop` covers every loss below n for n≥3.
* [Boundary.lean](Boundary.lean) proves that loss n forces a blocked cell adjacent to an off-diagonal corner. The deficit recurrence rules out all additional blockers except that corner. `neClass` handles the top-right half and `transposeTally` transports the proof to the other half. `nearLoss` proves the converse for both neighbors and both choices of the corner bit.
* [Eight.lean](Eight.lean) lists the eight triples of Boolean choices. `decodeBoard` proves distinctness, `boundaryCount` verifies the count, and `allEight` proves exhaustiveness. `eightAtBoundary` concludes that exactly eight labelled boards have count M−n for every n≥3. `forbiddenInterval` proves that both endpoints M−n and M−2 are attainable and all integers strictly between them are missing for n≥4.

## Density proof by module

1. [Capacity.lean](Capacity.lean) compares C(m,⌊3m/7⌋)² with the capacity of the fixed-radix construction. It uses Pascal induction with weights 4 and 3 and exact integer arithmetic.
2. [Interval.lean](Interval.lean) proves the subset-sum coverage lemma and checks the successive weight ratio including rounding. [Density.lean](Density.lean) derives the desired interval and density inequality from an intermediate structure named `Geometry`.
3. [Reflection.lean](Reflection.lean) defines the main mask and bounds losses by a reflected Pascal tally. [Cut.lean](Cut.lean) proves the exact sum at the middle layer and the effect of opening an arbitrary selection of cells there. [Select.lean](Select.lean) converts the abstract subset choices to such a selection with no repeated indices.
4. [Strip.lean](Strip.lean) uses `Grid.block` to construct the remainder in a separated strip. It clips each block below its output, carries the signal across unused columns and discharges it at the specified exit row.
5. [Join.lean](Join.lean) checks the combined tally cell by cell. The theorem `independent` discharges the last premise of `needsJoin`, yielding both unconditional theorems. No enumeration, external computation or numerical input is used.
6. [Decay.lean](Decay.lean) compares successive binomial coefficients up to index 255m/256. It proves that every 96 steps at least double the coefficient and uses this to bound both the number of missing values and the distance to the first gap.

## Scope

The formalization defines path counts by the cell recurrence. [Grid.wordInterval](Audit.lean) gives a route-list version of the earlier first-gap bound. For the stronger density interval, apply [Grid.wordEquivalence](Words.lean) to [Grid.Density.denseInterval](Join.lean) at n=m+1. This gives a duplicate-free list of routes of the prescribed length. [Grid.boardEquivalence](Corners.lean) gives the corresponding finite Boolean board. For the real limits in Theorem 1, see Section 6 of the [paper](../../density.pdf). The proofs do not certify Python or C++ source code, the full finite OEIS histogram, the general two-corner polynomial formula, the sharper real exponential error estimate or priority in the literature. Section 9 of the paper explains how the formal witness can differ from the diagram while preserving the terminal count.
