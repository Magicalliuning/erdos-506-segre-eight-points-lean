module

public import Erdos506Segre

@[expose] public section

namespace Erdos506

open EuclideanGeometry

theorem erdos_506.variants.segre_n_eq_eight :
    ∃ P : Finset ℝ²,
      P.card = 8 ∧ ¬ Collinear ℝ (P : Set ℝ²) ∧ ¬ Cospherical (P : Set ℝ²) ∧
      numCircles (P : Set ℝ²) < (8 - 1).choose 2 :=
  Erdos506Segre.segre_n_eq_eight_proof

end Erdos506
