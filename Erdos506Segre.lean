module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos506

open EuclideanGeometry

/--
The number of circles determined by a set of points `P` in the plane: the number of distinct
circles (spheres) passing through at least three of the points of `P`.
-/
noncomputable def numCircles (P : Set ℝ²) : ℕ :=
  Set.ncard { s : Sphere ℝ² | 3 ≤ {p ∈ P | p ∈ s}.ncard }

end Erdos506

namespace Erdos506Segre

open EuclideanGeometry Erdos506

/-- Construct a point in `ℝ²` from its two real coordinates. -/
noncomputable def pt (x y : ℝ) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] theorem pt_apply_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_apply_one (x y : ℝ) : pt x y 1 = y := rfl

theorem eq_of_coords {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem dist_sq_eq (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- The unit circle centered at the origin. -/
noncomputable def unitCircle : Sphere ℝ² :=
  ⟨pt 0 0, 1⟩

theorem mem_unitCircle_iff (p : ℝ²) : p ∈ unitCircle ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  rw [EuclideanGeometry.mem_sphere]
  change dist p (pt 0 0) = 1 ↔ p 0 ^ 2 + p 1 ^ 2 = 1
  have hsq : dist p (pt 0 0) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [dist_sq_eq]; simp
  constructor
  · intro h; rw [← hsq, h]; norm_num
  · intro h
    have hnn : 0 ≤ dist p (pt 0 0) := dist_nonneg
    nlinarith

/-- Seven rational points on the unit circle, containing three antipodal pairs. -/
noncomputable def qPt : Fin 7 → ℝ²
  | ⟨0, _⟩ => pt 1 0
  | ⟨1, _⟩ => pt (-1) 0
  | ⟨2, _⟩ => pt 0 1
  | ⟨3, _⟩ => pt 0 (-1)
  | ⟨4, _⟩ => pt (3 / 5) (4 / 5)
  | ⟨5, _⟩ => pt (-3 / 5) (-4 / 5)
  | ⟨6, _⟩ => pt (4 / 5) (3 / 5)

theorem qPt_mem_unitCircle (i : Fin 7) : qPt i ∈ unitCircle := by
  rw [mem_unitCircle_iff]
  fin_cases i <;> norm_num [qPt]

theorem qPt_injective : Function.Injective qPt := by
  intro i j hij
  have h0 : qPt i 0 = qPt j 0 := congrArg (fun p : ℝ² => p 0) hij
  have h1 : qPt i 1 = qPt j 1 := congrArg (fun p : ℝ² => p 1) hij
  fin_cases i <;> fin_cases j
  all_goals first | rfl | (simp [qPt] at h0 h1; try linarith)

theorem origin_ne_qPt (i : Fin 7) : pt 0 0 ≠ qPt i := by
  intro h
  have h0 : pt 0 0 0 = qPt i 0 := congrArg (fun p : ℝ² => p 0) h
  have h1 : pt 0 0 1 = qPt i 1 := congrArg (fun p : ℝ² => p 1) h
  fin_cases i
  all_goals (simp [qPt] at h0 h1; try linarith)

/-- Our 8-point configuration: the origin together with `7` rational points on the unit circle. -/
noncomputable def P8 : Finset ℝ² :=
  insert (pt 0 0) (Finset.univ.image qPt)

theorem P8_card : P8.card = 8 := by
  rw [P8, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective _ qPt_injective]
    simp
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact origin_ne_qPt i hi.symm

theorem not_collinear_P8 : ¬ Collinear ℝ (P8 : Set ℝ²) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hv⟩
  have hO : pt 0 0 ∈ (P8 : Set ℝ²) := by simp [P8]
  have hX : pt 1 0 ∈ (P8 : Set ℝ²) := by
    simp only [P8, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range]
    exact Or.inr ⟨0, rfl⟩
  have hY : pt 0 1 ∈ (P8 : Set ℝ²) := by
    simp only [P8, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range]
    exact Or.inr ⟨2, rfl⟩
  obtain ⟨r₀, hr₀⟩ := hv _ hO
  obtain ⟨r₁, hr₁⟩ := hv _ hX
  obtain ⟨r₂, hr₂⟩ := hv _ hY
  have hO0 : (0 : ℝ) = r₀ * v 0 + p₀ 0 := by simpa using congrArg (fun p : ℝ² => p 0) hr₀
  have hO1 : (0 : ℝ) = r₀ * v 1 + p₀ 1 := by simpa using congrArg (fun p : ℝ² => p 1) hr₀
  have hX0 : (1 : ℝ) = r₁ * v 0 + p₀ 0 := by simpa using congrArg (fun p : ℝ² => p 0) hr₁
  have hX1 : (0 : ℝ) = r₁ * v 1 + p₀ 1 := by simpa using congrArg (fun p : ℝ² => p 1) hr₁
  have hY0 : (0 : ℝ) = r₂ * v 0 + p₀ 0 := by simpa using congrArg (fun p : ℝ² => p 0) hr₂
  have hY1 : (1 : ℝ) = r₂ * v 1 + p₀ 1 := by simpa using congrArg (fun p : ℝ² => p 1) hr₂
  have h10 : (r₁ - r₀) * v 0 = 1 := by linarith
  have h11 : (r₁ - r₀) * v 1 = 0 := by linarith
  have h20 : (r₂ - r₀) * v 0 = 0 := by linarith
  have h21 : (r₂ - r₀) * v 1 = 1 := by linarith
  nlinarith

theorem not_cospherical_P8 : ¬ Cospherical (P8 : Set ℝ²) := by
  rintro ⟨c, r, hr⟩
  have hO : dist (pt 0 0) c = r := hr _ (by simp [P8])
  have hX : dist (pt 1 0) c = r := hr _ (by
    simp only [P8, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range]
    exact Or.inr ⟨0, rfl⟩)
  have hNX : dist (pt (-1) 0) c = r := hr _ (by
    simp only [P8, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range]
    exact Or.inr ⟨1, rfl⟩)
  have sqO : (0 - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := by
    have := dist_sq_eq (pt 0 0) c; rw [hO] at this; simpa using this.symm
  have sqX : (1 - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := by
    have := dist_sq_eq (pt 1 0) c; rw [hX] at this; simpa using this.symm
  have sqNX : (-1 - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := by
    have := dist_sq_eq (pt (-1) 0) c; rw [hNX] at this; simpa using this.symm
  linarith

/-- Any three points on the unit circle satisfying a linear relation have a duplicate. -/
theorem unitCircle_det_zero_imp_eq {a b c : ℝ²}
    (ha : a ∈ unitCircle) (hb : b ∈ unitCircle) (hc : c ∈ unitCircle)
    (hdet : (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0)) :
    a = b ∨ a = c ∨ b = c := by
  rw [mem_unitCircle_iff] at ha hb hc
  by_cases hab : a = b
  · exact Or.inl hab
  right
  set u0 := b 0 - a 0
  set u1 := b 1 - a 1
  set v0 := c 0 - a 0
  set v1 := c 1 - a 1
  have hu : u0 ^ 2 + u1 ^ 2 ≠ 0 := by
    intro h
    have h0 : u0 = 0 := by nlinarith
    have h1 : u1 = 0 := by nlinarith
    exact hab (eq_of_coords (by linarith) (by linarith))
  set t := (u0 * v0 + u1 * v1) / (u0 ^ 2 + u1 ^ 2)
  have hv0 : v0 = t * u0 := by
    dsimp only [t]
    field_simp [hu]
    linear_combination -u1 * hdet
  have hv1 : v1 = t * u1 := by
    dsimp only [t]
    field_simp [hu]
    linear_combination u0 * hdet
  have hbu : 2 * (a 0 * u0 + a 1 * u1) + (u0 ^ 2 + u1 ^ 2) = 0 := by
    have : (a 0 + u0) ^ 2 + (a 1 + u1) ^ 2 = 1 := by simpa [u0, u1] using hb
    nlinarith
  have hcv : 2 * t * (a 0 * u0 + a 1 * u1) + t ^ 2 * (u0 ^ 2 + u1 ^ 2) = 0 := by
    have : (a 0 + t * u0) ^ 2 + (a 1 + t * u1) ^ 2 = 1 := by
      have hc0 : c 0 = a 0 + t * u0 := by linarith
      have hc1 : c 1 = a 1 + t * u1 := by linarith
      rw [← hc0, ← hc1]; exact hc
    nlinarith
  have ht : (t ^ 2 - t) * (u0 ^ 2 + u1 ^ 2) = 0 := by
    linear_combination hcv - t * hbu
  rcases mul_eq_zero.mp ht with ht01 | hcontra
  · have ht' : t = 0 ∨ t = 1 := by
      have : t * (t - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rcases ht' with ht0 | ht1
    · left
      rw [ht0] at hv0 hv1
      exact eq_of_coords (by linarith) (by linarith)
    · right
      rw [ht1] at hv0 hv1
      exact eq_of_coords (by linarith) (by linarith)
  · exact absurd hcontra hu

/-- Any circle other than `unitCircle` intersects `unitCircle` in at most two points. -/
theorem sphere_ne_unitCircle_three_pts {s : Sphere ℝ²} (hs : s ≠ unitCircle)
    {a b c : ℝ²} (haU : a ∈ unitCircle) (hbU : b ∈ unitCircle) (hcU : c ∈ unitCircle)
    (haS : a ∈ s) (hbS : b ∈ s) (hcS : c ∈ s) :
    a = b ∨ a = c ∨ b = c := by
  have haU' := (mem_unitCircle_iff a).mp haU
  have hbU' := (mem_unitCircle_iff b).mp hbU
  have hcU' := (mem_unitCircle_iff c).mp hcU
  rw [EuclideanGeometry.mem_sphere] at haS hbS hcS
  have haSq : (a 0 - s.center 0) ^ 2 + (a 1 - s.center 1) ^ 2 = s.radius ^ 2 := by
    rw [← dist_sq_eq, haS]
  have hbSq : (b 0 - s.center 0) ^ 2 + (b 1 - s.center 1) ^ 2 = s.radius ^ 2 := by
    rw [← dist_sq_eq, hbS]
  have hcSq : (c 0 - s.center 0) ^ 2 + (c 1 - s.center 1) ^ 2 = s.radius ^ 2 := by
    rw [← dist_sq_eq, hcS]
  have hlinB : s.center 0 * (b 0 - a 0) + s.center 1 * (b 1 - a 1) = 0 := by linarith
  have hlinC : s.center 0 * (c 0 - a 0) + s.center 1 * (c 1 - a 1) = 0 := by linarith
  by_cases hc0 : s.center = pt 0 0
  · exfalso
    apply hs
    cases s with
    | mk center radius =>
      dsimp only at hc0 haS
      subst hc0
      have hr : radius = 1 := by
        rw [← haS]
        exact (EuclideanGeometry.mem_sphere.mp haU)
      subst hr
      rfl
  · have hnz : s.center 0 ≠ 0 ∨ s.center 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hc0 (eq_of_coords h.1 h.2)
    have hdet : (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) := by
      rcases hnz with h0 | h1
      · have : s.center 0 * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
          linear_combination (c 1 - a 1) * hlinB - (b 1 - a 1) * hlinC
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' h0
        · linarith
      · have : s.center 1 * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
          linear_combination -(c 0 - a 0) * hlinB + (b 0 - a 0) * hlinC
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' h1
        · linarith
    exact unitCircle_det_zero_imp_eq haU hbU hcU hdet

/-- No circle passes through the origin and a pair of antipodal points on the unit circle. -/
theorem not_mem_sphere_antipodal {s : Sphere ℝ²} {u v : ℝ²}
    (hu : u ∈ unitCircle) (hanti : v 0 = -u 0 ∧ v 1 = -u 1)
    (hO : pt 0 0 ∈ s) (huS : u ∈ s) (hvS : v ∈ s) : False := by
  have hu' := (mem_unitCircle_iff u).mp hu
  rw [EuclideanGeometry.mem_sphere] at hO huS hvS
  have sqO : (0 - s.center 0) ^ 2 + (0 - s.center 1) ^ 2 = s.radius ^ 2 := by
    have := dist_sq_eq (pt 0 0) s.center; rw [hO] at this; simpa using this.symm
  have sqU : (u 0 - s.center 0) ^ 2 + (u 1 - s.center 1) ^ 2 = s.radius ^ 2 := by
    rw [← dist_sq_eq u s.center, huS]
  have sqV : (-u 0 - s.center 0) ^ 2 + (-u 1 - s.center 1) ^ 2 = s.radius ^ 2 := by
    rw [← hanti.1, ← hanti.2, ← dist_sq_eq v s.center, hvS]
  linarith

/-- Two circles passing through the origin and two non-antipodal distinct unit-circle points agree. -/
theorem sphere_unique_of_origin_two_pts {s₁ s₂ : Sphere ℝ²} {u v : ℝ²}
    (hu : u ∈ unitCircle) (hv : v ∈ unitCircle)
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0)
    (hO1 : pt 0 0 ∈ s₁) (hu1 : u ∈ s₁) (hv1 : v ∈ s₁)
    (hO2 : pt 0 0 ∈ s₂) (hu2 : u ∈ s₂) (hv2 : v ∈ s₂) : s₁ = s₂ := by
  have hu' := (mem_unitCircle_iff u).mp hu
  have hv' := (mem_unitCircle_iff v).mp hv
  rw [EuclideanGeometry.mem_sphere] at hO1 hu1 hv1 hO2 hu2 hv2
  have eqO1 : s₁.center 0 ^ 2 + s₁.center 1 ^ 2 = s₁.radius ^ 2 := by
    have := dist_sq_eq (pt 0 0) s₁.center; rw [hO1] at this; simp at this; linarith
  have eqU1 : (u 0 - s₁.center 0) ^ 2 + (u 1 - s₁.center 1) ^ 2 = s₁.radius ^ 2 := by
    rw [← dist_sq_eq, hu1]
  have eqV1 : (v 0 - s₁.center 0) ^ 2 + (v 1 - s₁.center 1) ^ 2 = s₁.radius ^ 2 := by
    rw [← dist_sq_eq, hv1]
  have eqO2 : s₂.center 0 ^ 2 + s₂.center 1 ^ 2 = s₂.radius ^ 2 := by
    have := dist_sq_eq (pt 0 0) s₂.center; rw [hO2] at this; simp at this; linarith
  have eqU2 : (u 0 - s₂.center 0) ^ 2 + (u 1 - s₂.center 1) ^ 2 = s₂.radius ^ 2 := by
    rw [← dist_sq_eq, hu2]
  have eqV2 : (v 0 - s₂.center 0) ^ 2 + (v 1 - s₂.center 1) ^ 2 = s₂.radius ^ 2 := by
    rw [← dist_sq_eq, hv2]
  have h1 : u 0 * (s₁.center 0 - s₂.center 0) + u 1 * (s₁.center 1 - s₂.center 1) = 0 := by
    linarith
  have h2 : v 0 * (s₁.center 0 - s₂.center 0) + v 1 * (s₁.center 1 - s₂.center 1) = 0 := by
    linarith
  have hc0 : s₁.center 0 = s₂.center 0 := by
    have : (u 0 * v 1 - u 1 * v 0) * (s₁.center 0 - s₂.center 0) = 0 := by
      linear_combination v 1 * h1 - u 1 * h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hdet
    · linarith
  have hc1 : s₁.center 1 = s₂.center 1 := by
    have : (u 0 * v 1 - u 1 * v 0) * (s₁.center 1 - s₂.center 1) = 0 := by
      linear_combination -v 0 * h1 + u 0 * h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hdet
    · linarith
  have hcenter : s₁.center = s₂.center := eq_of_coords hc0 hc1
  cases s₁ with
  | mk c₁ r₁ =>
    cases s₂ with
    | mk c₂ r₂ =>
      dsimp only at hcenter hO1 hO2
      subst hcenter
      have hr : r₁ = r₂ := by rw [← hO1, hO2]
      subst hr
      rfl

/-- Boolean test for the 18 non-antipodal ordered pairs `(i, j)` with `i < j` in `Fin 7`. -/
def isGoodPair (ij : Fin 7 × Fin 7) : Bool :=
  decide (ij.1 < ij.2) &&
    !( (ij.1 == 0 && ij.2 == 1) || (ij.1 == 2 && ij.2 == 3) || (ij.1 == 4 && ij.2 == 5) )

def goodPairs : Finset (Fin 7 × Fin 7) :=
  Finset.univ.filter (fun ij => isGoodPair ij = true)

theorem goodPairs_card : goodPairs.card = 18 := by decide

theorem qPt_det_ne_zero_of_good {ij : Fin 7 × Fin 7} (h : ij ∈ goodPairs) :
    qPt ij.1 0 * qPt ij.2 1 - qPt ij.1 1 * qPt ij.2 0 ≠ 0 := by
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [goodPairs, isGoodPair] at h <;> norm_num [qPt]

theorem qPt_antipodal_of_not_good {i j : Fin 7} (hlt : i < j) (hng : (i, j) ∉ goodPairs) :
    qPt j 0 = -qPt i 0 ∧ qPt j 1 = -qPt i 1 := by
  fin_cases i <;> fin_cases j <;> simp [goodPairs, isGoodPair] at hlt hng <;> norm_num [qPt]

theorem exists_goodPair_of_circle_ne {s : Sphere ℝ²} (hs : s ≠ unitCircle)
    (hcard : 3 ≤ {p ∈ (P8 : Set ℝ²) | p ∈ s}.ncard) :
    pt 0 0 ∈ s ∧ ∃ ij ∈ goodPairs, qPt ij.1 ∈ s ∧ qPt ij.2 ∈ s := by
  have hfin : ({p ∈ (P8 : Set ℝ²) | p ∈ s}).Finite := (P8.finite_toSet).subset fun _ h => h.1
  have h1lt : 1 < {p ∈ (P8 : Set ℝ²) | p ∈ s}.ncard := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard hfin).mp h1lt
  have hcard3 : 2 < {p ∈ (P8 : Set ℝ²) | p ∈ s}.ncard := by omega
  have hex3 : ∃ z ∈ {p ∈ (P8 : Set ℝ²) | p ∈ s}, z ≠ x ∧ z ≠ y := by
    by_contra h
    push Not at h
    have hsub : {p ∈ (P8 : Set ℝ²) | p ∈ s} ⊆ ({x, y} : Set ℝ²) := by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (h z hz hzx)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({x, y} : Set ℝ²).ncard ≤ 2 := Set.ncard_insert_le _ _ |>.trans (by simp)
    omega
  obtain ⟨z, hz, hzx, hzy⟩ := hex3
  -- At least one of x, y, z must be the origin (else all 3 are on unitCircle, impossible by hs)
  have horig : x = pt 0 0 ∨ y = pt 0 0 ∨ z = pt 0 0 := by
    by_contra hno
    push Not at hno
    have hmemU : ∀ p ∈ (P8 : Set ℝ²), p ≠ pt 0 0 → p ∈ unitCircle := by
      intro p hp hne
      simp only [P8, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hp
      rcases hp with rfl | ⟨i, rfl⟩
      · exact absurd rfl hne
      · exact qPt_mem_unitCircle i
    have h3 := sphere_ne_unitCircle_three_pts hs
      (hmemU x hx.1 hno.1) (hmemU y hy.1 hno.2.1) (hmemU z hz.1 hno.2.2) hx.2 hy.2 hz.2
    rcases h3 with rfl | rfl | rfl
    · exact hxy rfl
    · exact hzx rfl
    · exact hzy rfl
  -- Extract the origin and the other two distinct points (which lie in image qPt)
  have extract : ∀ a b : ℝ², a ∈ (P8 : Set ℝ²) → b ∈ (P8 : Set ℝ²) →
      a ∈ s → b ∈ s → a ≠ pt 0 0 → b ≠ pt 0 0 → a ≠ b → pt 0 0 ∈ s →
      ∃ ij ∈ goodPairs, qPt ij.1 ∈ s ∧ qPt ij.2 ∈ s := by
    intro a b haP hbP haS hbS haO hbO hab hOS
    have getIdx : ∀ p ∈ (P8 : Set ℝ²), p ≠ pt 0 0 → ∃ i : Fin 7, qPt i = p := by
      intro p hp hne
      simp only [P8, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hp
      rcases hp with rfl | ⟨i, rfl⟩
      · exact absurd rfl hne
      · exact ⟨i, rfl⟩
    obtain ⟨i, rfl⟩ := getIdx a haP haO
    obtain ⟨j, rfl⟩ := getIdx b hbP hbO
    have hij : i ≠ j := fun h => hab (congrArg qPt h)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · by_cases hg : (i, j) ∈ goodPairs
      · exact ⟨(i, j), hg, haS, hbS⟩
      · exact absurd (not_mem_sphere_antipodal (qPt_mem_unitCircle i)
          (qPt_antipodal_of_not_good hlt hg) hOS haS hbS) False.elim
    · by_cases hg : (j, i) ∈ goodPairs
      · exact ⟨(j, i), hg, hbS, haS⟩
      · exact absurd (not_mem_sphere_antipodal (qPt_mem_unitCircle j)
          (qPt_antipodal_of_not_good hgt hg) hOS hbS haS) False.elim
  rcases horig with rfl | rfl | rfl
  · exact ⟨hx.2, extract y z hy.1 hz.1 hy.2 hz.2 hxy.symm hzx hzy.symm hx.2⟩
  · exact ⟨hy.2, extract x z hx.1 hz.1 hx.2 hz.2 hxy hzy hzx.symm hy.2⟩
  · exact ⟨hz.2, extract x y hx.1 hy.1 hx.2 hy.2 hzx.symm hzy.symm hxy hz.2⟩

theorem numCircles_P8_le : numCircles (P8 : Set ℝ²) ≤ 19 := by
  classical
  let C : Set (Sphere ℝ²) := { s : Sphere ℝ² | 3 ≤ {p ∈ (P8 : Set ℝ²) | p ∈ s}.ncard }
  change C.ncard ≤ 19
  let T : Set (Option (Fin 7 × Fin 7)) :=
    insert none (some '' (goodPairs : Set (Fin 7 × Fin 7)))
  have hTfin : T.Finite := by
    exact (goodPairs.finite_toSet.image some).insert none
  have hTcard : T.ncard ≤ 19 := by
    have h1 : T.ncard ≤ (some '' (goodPairs : Set (Fin 7 × Fin 7))).ncard + 1 :=
      Set.ncard_insert_le _ _
    have h2 : (some '' (goodPairs : Set (Fin 7 × Fin 7))).ncard = goodPairs.card := by
      rw [Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_coe_finset]
    rw [h2, goodPairs_card] at h1
    omega
  -- Map each circle in C to `none` if it is `unitCircle`, else to a witnessed `some ij` in `goodPairs`
  let φ : Sphere ℝ² → Option (Fin 7 × Fin 7) := fun s =>
    if h : s ∈ C ∧ s ≠ unitCircle then
      some (exists_goodPair_of_circle_ne h.2 h.1).2.choose
    else
      none
  have hle : C.ncard ≤ T.ncard := by
    refine Set.ncard_le_ncard_of_injOn φ ?_ ?_ hTfin
    · intro s hs
      by_cases hU : s = unitCircle
      · simp [φ, hU, T]
      · have hcond : s ∈ C ∧ s ≠ unitCircle := ⟨hs, hU⟩
        simp only [φ, dite_eq_left hcond, T, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
        exact Or.inr ⟨_, (exists_goodPair_of_circle_ne hU hs).2.choose_spec.1, rfl⟩
    · intro s₁ hs₁ s₂ hs₂ hφ
      by_cases hU1 : s₁ = unitCircle <;> by_cases hU2 : s₂ = unitCircle
      · rw [hU1, hU2]
      · exfalso
        have hcond2 : s₂ ∈ C ∧ s₂ ≠ unitCircle := ⟨hs₂, hU2⟩
        simp [φ, hU1, dite_eq_left hcond2] at hφ
      · exfalso
        have hcond1 : s₁ ∈ C ∧ s₁ ≠ unitCircle := ⟨hs₁, hU1⟩
        simp [φ, hU2, dite_eq_left hcond1] at hφ
      · have hcond1 : s₁ ∈ C ∧ s₁ ≠ unitCircle := ⟨hs₁, hU1⟩
        have hcond2 : s₂ ∈ C ∧ s₂ ≠ unitCircle := ⟨hs₂, hU2⟩
        simp only [φ, dite_eq_left hcond1, dite_eq_left hcond2, Option.some.injEq] at hφ
        have hex1 := exists_goodPair_of_circle_ne hU1 hs₁
        have hex2 := exists_goodPair_of_circle_ne hU2 hs₂
        set ij := hex1.2.choose
        have hij_mem : ij ∈ goodPairs := hex1.2.choose_spec.1
        have hij_s1 : qPt ij.1 ∈ s₁ ∧ qPt ij.2 ∈ s₁ := hex1.2.choose_spec.2
        have hij_s2 : qPt ij.1 ∈ s₂ ∧ qPt ij.2 ∈ s₂ := by
          rw [hφ]
          exact hex2.2.choose_spec.2
        exact sphere_unique_of_origin_two_pts (qPt_mem_unitCircle ij.1) (qPt_mem_unitCircle ij.2)
          (qPt_det_ne_zero_of_good hij_mem) hex1.1 hij_s1.1 hij_s1.2 hex2.1 hij_s2.1 hij_s2.2
  exact hle.trans hTcard

/-- Main proof of `Erdos506.erdos_506.variants.segre_n_eq_eight`. -/
theorem segre_n_eq_eight_proof :
    ∃ P : Finset ℝ²,
      P.card = 8 ∧ ¬ Collinear ℝ (P : Set ℝ²) ∧ ¬ Cospherical (P : Set ℝ²) ∧
      numCircles (P : Set ℝ²) < (8 - 1).choose 2 := by
  refine ⟨P8, P8_card, not_collinear_P8, not_cospherical_P8, ?_⟩
  have h19 : numCircles (P8 : Set ℝ²) ≤ 19 := numCircles_P8_le
  have h21 : (8 - 1).choose 2 = 21 := by decide
  omega

end Erdos506Segre
