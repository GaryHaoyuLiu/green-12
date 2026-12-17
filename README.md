# Green #12: machine-checked partial results

This repository contains dated research snapshots for [Ben Green's Open Problem 12 (p. 9)](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9). **It does not solve the unrestricted problem and makes no claim of priority.** The material has not been peer-reviewed. The proofs, formalizations and manuscript were developed in an AI-assisted research workflow with OpenAI Dot and collaborating AI agents. The audit checks the mathematical statements and proof dependencies, not novelty or publication status.

Let G be a finite abelian group of order N, and let A be a subset of size m. Let L count labelled tuples (x,y) in G^5 × G^5 with x_i + y_(i+d) in A for every i modulo 5 and d in {0,1,2}. Repetitions are permitted. The target is m^15 ≤ N^5 L.

## Verified statements

| Scope | Lean theorem / material |
| --- | --- |
| Density at least 1/7 | [11-page manuscript](research/green-seventh.pdf), [LaTeX](research/green-seventh.tex), [reproducible Lean project](artifacts/green12-seventh.zip) |
| Density at least 10/77 | `G12.green12_ten_seventy_sevenths`, [reproducible Lean project](artifacts/green12-10of77.zip) |
| Group order at most 480, with no density restriction | `G12.green12_order_480`, [browsable Lean sources](lean/green12-order480/formal/G12/Final480.lean), [reproducible Lean project](artifacts/green12-order480.zip) |
| Structural families and sufficient conditions | [Row covariance and a sparse quadratic family](artifacts/green12-row-bent-v1.zip), [sheared graph family](artifacts/green12-shear-v1.zip), [structured certificates](artifacts/green12-structured-certs-v2.zip) |
| Reductions, not solutions | [Transfer of a counterexample to function graphs](artifacts/green12-graph-v1.zip), [critical-scale equivalence](artifacts/green12-critical-v1.zip), [quadratically padded equivalence](artifacts/green12-quadratic-v1.zip) |

The structured bundle contains counterexamples **to stronger auxiliary statements or relaxations**, not a counterexample to Green #12. Each artifact documents its scope and the distinction between Lean proofs, exact computations, and paper arguments.

## Reproduction

For the primary theorem bundles, unzip the relevant archive and run `bash check.sh` at its root. The package installs or uses the pinned Lean toolchain and downloads the pinned Mathlib dependencies/cache. Review the script, then run it; a first build requires network access and adequate RAM/disk space. `Audit.lean` runs `#print axioms` on the formal theorems. The primary statements only require Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

For the 1/7 result, [additional independent checks](audit/) re-express the original count with different Lean formulations and verify a strict example right at the density boundary. This excludes reading the result as an identity. The manuscript treats only the frozen 1/7 result and gives the proof in ordinary mathematical notation. For structural snapshots without a `check.sh`, follow their own README.

Public snapshot: 2026-12-15. No repository-wide license has been selected.

## Supplement: 2026-12-16

See the [supplement index](supplement-20261216/INDEX.md) for new Lean reductions, conditional bounds, and verified smaller-density examples.

## Group order at most 640

The Lean theorem `G12.green12_order_640` proves Green #12 for every finite abelian group of order at most 640, with no density restriction. This extends the previous order-480 result and does not settle the unrestricted problem. [Download the Lean source and replay instructions](artifacts/green12-order640.zip).

## Density at least 1/8

The Lean theorem `G12.green12_one_eighth` proves Green #12 whenever the subset has density at least 1/8, including equality, in an arbitrary finite abelian group. This improves the previous 10/77 density threshold but does not settle the unrestricted problem. See the [proof notes](research/green-eighth.md) and [Lean source and replay instructions](artifacts/green12-eighth.zip).

## Density at least 16/129

The Lean theorem `G12.green12_sixteen_over_129` proves Green #12 for any subset of a finite abelian group satisfying `16 * |G| <= 129 * |A|`, including equality. This improves the 1/8 threshold and does not settle the unrestricted problem. See the [proof notes](research/green-16of129.md) and [Lean source and replay instructions](artifacts/green12-16of129.zip).

## Density at least 4/33

The Lean theorem `G12.green12_four_over_33` proves Green #12 for any subset of a finite abelian group satisfying `4 * |G| <= 33 * |A|`, including equality. This improves on 16/129, but does not settle the unrestricted problem. See the [proof notes](research/green-4of33.md) and [Lean source and replay instructions](artifacts/green12-4of33.zip).

## Density at least 3/25

The Lean theorem `G12.green12_three_over_25` proves Green #12 in every finite abelian group when `3 * |G| <= 25 * |A|`, including equality. This improves 4/33 and does not settle the unrestricted problem. See the [proof notes](research/green-3of25.md) and [Lean source and replay instructions](artifacts/green12-3of25.zip).

## Density at least 5/43

The Lean theorem `G12.green12_five_over_43` proves Green #12 in every finite abelian group when `5 * |G| <= 43 * |A|`, including equality. This improves 3/25 and does not settle the unrestricted problem. See the [proof notes](research/green-5of43.md) and [Lean source and replay instructions](artifacts/green12-5of43.zip).

## Density at least 4/35

The Lean theorem `G12.green12_four_over_35` proves Green #12 in every finite abelian group when `4 * |G| <= 35 * |A|`, including equality. This improves 5/43 and does not settle the unrestricted problem. See the [proof notes](research/green-4of35.md) and [Lean source and replay instructions](artifacts/green12-4of35.zip).

## Density at least 1/9

The count inequality is verified in Lean for every finite abelian group with density at least 1/9, including equality. This is not the unrestricted conjecture. See the [proof notes](research/green-ninth.md) and [Lean source and replay instructions](artifacts/green12-ninth.zip).

## Density at least 2/19

The count inequality is verified in Lean for every finite abelian group with density at least 2/19, including equality. This is not the unrestricted conjecture. See the [proof notes](research/green-2of19.md) and [Lean source and replay instructions](artifacts/green12-2of19.zip).

## Supplement: one binary winding bit

For an elementary binary group and one nontrivial character, the compressed count retaining only that character constraint is verified in Lean without a density hypothesis. This is a supplementary result, not the unrestricted conjecture. See the [proof notes](research/green-one-bit.md) and [Lean source and replay instructions](artifacts/green12-one-bit.zip).

## Supplement: sparse regular hosts with a spectral bound

A Lean-verified conditional result for square regular bipartite incidence matrices, including certain sparse cases with no fixed density floor. It requires the spectral and size hypotheses in the [proof notes](research/green-cheby-flat.md); see also the [Lean source](artifacts/green12-cheby-flat.zip). It does not change the unrestricted or universal density status.

## Supplement: affine graphs with surjective slope differences

A Lean-verified bound for the original fifteen constraints when the subset is an affine graph with pairwise surjective slope differences. The [proof notes](research/green-pencils.md) and [Lean source](artifacts/green12-pencils-v1.zip) state the structural hypothesis and strict surplus. This does not change the universal density threshold.

## Supplement: Two independent binary winding constraints

The normalized count retaining two independent sign character constraints is verified in Lean for arbitrary finite abelian groups and identical mean-one nonnegative weights. It is not the unrestricted count when the common kernel is nontrivial. See the [proof notes](research/green-two-bit-v1.md) and [Lean source](artifacts/green12-two-bit-v1.zip).

## Supplement: Signed axis-removal for sparse regular hosts

A Lean-verified sufficient condition for the original count in regular bipartite graphs, using spectral bounds and a signed fourth trace. This requires structural hypotheses and does not lower the universal density threshold. See the [proof notes](research/green-axis.md) and [Lean source](artifacts/green12-axis.zip).

## Verified closeout packages

[Scope and downloads for the five Lean-verified packages](research/green-verified-closeout.md). These are partial results; the unrestricted problem remains open in this repository.
