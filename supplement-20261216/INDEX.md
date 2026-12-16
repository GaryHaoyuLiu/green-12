# Green #12 · reductions, bounds and finite certificates

**Status.** Partial results only. Neither a general proof nor a counterexample.
The named Lean statements, with their hypotheses, determine the scope.

For a nonempty subset $A$ of a finite abelian group $G$, write $m=|A|$, $N=|G|$.
$L$ counts ordered pairs of five-tuples with $x_i+y_{i+j}\in A$ for all
$i\in\mathbb Z/5$ and $j=0,1,2$. Repetitions are allowed. The question is
whether $R=N^5L/m^{15}\ge1$ always holds. See [the count](G12/Cyclic.lean).

## Where to start

- [TypeOrbit](G12/TypeOrbit.lean): `edge_transitive_iff` reduces the universal question to edge-transitive hosts.
- [EdgeDual](G12/EdgeDual.lean) and [EdgeRoot](G12/EdgeRoot.lean): mixed nonnegative edge weights, and harmonic or logarithmic one-edge tests (`iff_all`, `iff_two`, `iff_harmonic`, `iff_smooth`). These equivalences quantify over **all** finite abelian groups, not just one fixed group.
- [RadialIff](RadialIff.lean) and [SingleUse](SingleUse.lean): `radial_iff`, `single_use_iff`, `radial_single_use_iff`. The special tests use graphs over a three-dimensional quadratic form or lists using each element of a set once, and allow an absolute uniform factor. They do not prove the required lower bound for those tests.
- [CornerMoment](G12/CornerMoment.lean) and [CornerCount](G12/CornerCount.lean): a corner-exchange bound and a fourth/fifth trace criterion for the count.
- [MemoryFinal](G12/MemoryFinal.lean) and [MemoryET](G12/MemoryET.lean): `green_of_memory` is conditional on edge regularity, a matrix bound and a scalar inequality. Edge transitivity supplies the regularity, **not** the other conditions.
- [MemoryGap](G12/MemoryGap.lean) and [MemoryGapSmall](G12/MemoryGapSmall.lean) certify only the explicit rational comparisons and finite sums stated there. No unformalized geometric or spectral identification of those constants is assumed.

## Two sufficient tests

Put $I_s=A\cap(A-s)$, $m_s=|I_s|$, $c_s(y)=|I_s\cap(A-y)|$,
$D_s=\sum_y c_s(y)^3$, and $C_s(y,v)=|I_s\cap(A-y)\cap(A-v)|$.
With $h_s(x)=\sum_{y,v} c_s(y)C_s(y,v)1_A(x+y)1_A(x+v)$ we have:

1. [Nonadjacent pins](G12/RootMomentLift.lean), `root_moment_count`:
   $L\ge N\sum_{s:m_s>0}D_s^3/m_s^4$.
2. [Adjacent pins](G12/RootAdjacentLift.lean), `adjacent_strong_count`:
   $L\ge (N/m)\sum_{s,x}h_s(x)^2$.

[The first example](G12/RootMomentExample.lean) has density $8/81$ and passes the first test while the older `oldRatio` is below one.
[The second example](G12/RootAdjacentExample.lean) has density $98/83521$ and passes the second while both `oldRatio` and the first test are below one.
These are **particular sets**, not universal density thresholds. Both examples satisfy the requested count inequality. [RootMomentWitness](G12/RootMomentWitness.lean) is an independent rational check of the first example.

## Reproduction

This directory contains the local Lean sources in dependency order, including common prerequisites. It needs no other checkout. Lean and Mathlib are pinned to v4.30.0; Mathlib is not vendored. With Elan and the Lean toolchain available, from this directory run:

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
bash check.sh
```

The script checks each source in a fresh output directory with one Lean worker. Check the printed axiom lists for the principal declarations. For an optional independent arithmetic check of the two pin examples, run `python3 -B certificates_exact.py` (standard library, Python 3.9+). The Python output is not a premise of the Lean proofs.
