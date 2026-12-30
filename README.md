# Erdős Problem 506 — Segre's Eight-Point Configuration (Lean 4)

Unconditional Lean 4 formalization of `Erdos506.erdos_506.variants.segre_n_eq_eight` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/506.lean).

## Main Result

- `Erdos506.erdos_506.variants.segre_n_eq_eight` (`Challenge.lean`, `Solution.lean`):
  there exists a set `P : Finset ℝ²` of `8` points, neither collinear nor cospherical, determining
  strictly fewer than `(8 - 1).choose 2 = 21` circles.

## Proof Outline

We take the origin `(0, 0)` together with `7` rational points on the unit circle `x² + y² = 1`
containing `3` antipodal pairs: `(±1, 0)`, `(0, ±1)`, `(±3/5, ±4/5)`, and `(4/5, 3/5)`.

- Any circle other than the unit circle intersects the unit circle in at most `2` points, so it
  must pass through `(0, 0)` and a non-antipodal pair on the unit circle.
- Each such non-antipodal pair uniquely determines the circle through it and the origin.
- Out of `C(7, 2) = 21` pairs, `3` are antipodal, giving `numCircles P ≤ 1 + 18 = 19 < 21`.

## Verification

```bash
./scripts/verify-comparator.sh
```

Built with Lean `v4.35.0` and pure Mathlib (no custom axioms, zero `sorry` outside `Challenge.lean`).
