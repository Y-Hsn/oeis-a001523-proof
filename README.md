# Stacks & Zippers (`OEIS A001523` / `A342528`)

Human, Python, and Lean 4 proofs of Chaz Reid's conjecture (26 Nov 2026, [OEIS A001523](https://oeis.org/A001523) / [OEIS A342528](https://oeis.org/A342528)):

For every integer $n \ge 2$,

$$a(n) - a(n - 1) = b(n - 1),$$

where:
- $a(n)$ counts **weakly unimodal compositions** of $n$ ("Stacks"),
- $b(n)$ counts **alternating weakly decreasing compositions** of $n$ ("Zippers": $q_i \ge q_{i+2}$).

## Proof Idea

Translate both sides into the same world of partition pairs $(\lambda, \mu)$:
1. **Stacks** split at their first peak and Ferrers-conjugate into pairs with $\ell(\lambda) > \ell(\mu)$.
2. **Zippers** unzip into odd and even subsequences, giving pairs with $\ell(\lambda) - \ell(\mu) \in \{0, 1\}$.
3. A direct two-case bijection maps every Stack of $n$ onto either a Stack of $n-1$ or a Zipper of $n-1$:
   - **Move 1 ($1 \in \lambda$):** Pop the trailing $1$ from $\lambda$ (still taller $\to$ smaller Stack; tied $\to$ even Zipper).
   - **Move 2 ($1 \notin \lambda$, every part $\ge 2$):** Shave the front column off $\lambda$, drop $1$ block, and snap the remaining strip onto $\mu$ (difference locks to $1 \to$ odd Zipper, uniquely reversible via the new overhang $1$s in $\mu$).

## Files

- `PROOF.md`: complete human proof with worked examples.
- `StacksZippers.lean`: self-contained Lean 4 + Mathlib proof (`StacksZippers.stacks_and_zippers`).
- `statements/oeis-a001523.lean` & `proofs/oeis-a001523.lean`: LeftToSolve-shaped statement and `OMA.solution` bridge.
- `verify_bijection.py`: exhaustive two-sided bijection verification for $2 \le n \le 15$ (up to $a(15) = 1765 = 1183 + 582$).

## Verification

- Checked with Lean `v4.33.1` and Mathlib (`formal-conjectures` pin `9097e2f`): compiles cleanly in ~25 seconds with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- `python -I verify_bijection.py` passes exhaustively for every $2 \le n \le 15$.

License: Apache-2.0.
