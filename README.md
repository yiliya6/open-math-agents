# Lean proofs for OEIS conjectures

This Lean 4 project collects formal proofs for four OEIS conjecture targets and the permutation theorem for A373860. The greedy sequences are defined in Lean, and the proofs quantify over the full ranges stated below.

| Sequence | Verified result | Lean theorem |
| --- | --- | --- |
| [A342645](https://oeis.org/A342645) | The diagonal \(T(n,n-m)\) agrees for every \(n\ge m\) with a rational polynomial of exact degree \(2m\) and leading coefficient \(1/(2^m m!)\). The proof connects the triangle to its Euler product. | [`A342645Std.product_main`](LeanOeis/A342645Product.lean) |
| [A373390](https://oeis.org/A373390) | Every prime greater than 3 occurs and has exactly one earlier multiple. Prime values and first appearances of prime divisors occur in prime order. | [`A373390.main`](LeanOeis/A373390Sequence.lean) |
| [A374612](https://oeis.org/A374612) | The prescribed greedy sequence is a permutation of the positive integers. | [`A374612.main`](LeanOeis/A374612Permutation.lean) |
| [A374645](https://oeis.org/A374645) | The prescribed greedy sequence from 1, 6, 2 is a permutation of the positive integers. | [`A374645.main`](LeanOeis/A374645Sequence.lean) |
| [A373860](https://oeis.org/A373860) | The permutation theorem, corresponding to the Left to Solve subproblem H1. The separate fixed-point classification is checked through index 124. | [`A373860Sequence.positive_bijection`](LeanOeis/A373860Sequence.lean) |

## Verify locally

With [elan](https://github.com/leanprover/elan) installed, run these commands from the project directory. The toolchain is pinned to Lean 4.33.1. The project uses the Lean standard library.

```sh
lake build
lake env lean --trust=0 LeanOeis.lean
```

The second command prints the axiom dependencies of all five results. The proofs use only `propext`, `Classical.choice`, and `Quot.sound`.

## Left to Solve

The [A374645 H2 source](left-to-solve/proofs/oeis-a374645.R1.H2.lean) connects the executable sequence to the official upstream definition and proves surjectivity against the registered Lean target. That file imports the upstream reduction and is checked in a Left to Solve checkout. [H2 statement](https://lefttosolve.com/p/oeis-a374645.R1.H2)

The source code is available under the [Apache License 2.0](LICENSE).
