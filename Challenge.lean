module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Erdős Problem 506 — Segre's Eight-Point Configuration (`n = 8`)

Matching `FormalConjectures/ErdosProblems/506.lean` (`Erdos506.erdos_506.variants.segre_n_eq_eight`).
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos506

open EuclideanGeometry

/--
The number of circles determined by a set of points `P` in the plane: the number of distinct
circles (spheres) passing through at least three of the points of `P`.
-/
noncomputable def numCircles (P : Set ℝ²) : ℕ :=
  Set.ncard { s : Sphere ℝ² | 3 ≤ {p ∈ P | p ∈ s}.ncard }

/--
Segre's observation: there exists a set of `8` points in `ℝ²`, not all collinear and not all
cospherical, determining strictly fewer than `C(7, 2) = 21` circles.
-/
theorem erdos_506.variants.segre_n_eq_eight :
    ∃ P : Finset ℝ²,
      P.card = 8 ∧ ¬ Collinear ℝ (P : Set ℝ²) ∧ ¬ Cospherical (P : Set ℝ²) ∧
      numCircles (P : Set ℝ²) < (8 - 1).choose 2 := by
  sorry

end Erdos506
