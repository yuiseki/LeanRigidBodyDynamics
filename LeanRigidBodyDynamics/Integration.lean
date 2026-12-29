/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanRigidBodyDynamics.Dynamics

/-!
# Discrete time

Orientation:
* `euler_not_rotation`: Euler's step `R + h R (hat ω)` leaves the rotations, by `-h² (hat ω)²`.
* `normSq_eulerStep`: Euler's step for the quaternion lengthens it by the factor
  `1 + h² |ω|² / 4` (squared); `normStep_unit`: normalising repairs that, and
  `normStep_eq_turn`: **the normalised step is an exact turn about the axis `ω`, by the angle
  `2 arctan (h |ω| / 2)` instead of `h |ω|`**; `angle_error_le`: too little by at most `(h |ω|)³ / 12`.
* `turn_unit`, `iterate_isRot`: steps by unit quaternions stay in `SO(3)` for ever.
* `hasDerivAt_turn`: for constant `ω` the turn by `h |ω|` is the exact solution.

Position:
* `semiImplicit_eq`, `explicit_eq`: under constant acceleration both Euler methods in closed form;
  after the time `n h` they are off by `± n h² a / 2`, the velocity is exact.

Conserved quantities:
* `free_step_energy`, `free_step_angularMomentum`: **Euler's step for a free body never lowers the
  rotational energy nor the length of the angular momentum**, and raises them exactly by the
  terms given.

Accuracy:
* `local_error_le`: Euler's step is off by at most `M h²`.
* `global_error_le`: **any one-step method with a local error `ε` and the growth factor `1 + h L` is
  off by at most `ε / (h L) (exp (n h L) - 1)`** after `n` steps; `euler_converges`: for Euler's
  method this is `M h / L (exp (n h L) - 1)`, which goes to zero with `h`.
-/

namespace RigidBodyDynamics

open Matrix ComputationalGeometry.Camera Quaternion

/-! ## Orientation -/

/-- **Euler's step leaves the rotations.** -/
theorem euler_not_rotation {R : Mat3} (hR : IsRot R) (ω : Vec3) (h : ℝ) :
    (R + h • (R * hat ω))ᵀ * (R + h • (R * hat ω)) = 1 - h ^ 2 • (hat ω * hat ω) := by
  have e : R + h • (R * hat ω) = R * (1 + h • hat ω) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [e, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR.transpose_mul, Matrix.one_mul,
    transpose_add, transpose_one, transpose_smul, hat_transpose, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul,
    smul_neg, smul_smul]
  rw [sq]
  abel

/-- Euler's step for the quaternion. -/
noncomputable def eulerStep (h : ℝ) (ω : Vec3) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  q + h • ((1 / 2 : ℝ) • (q * pureQ ω))

theorem eulerStep_eq (h : ℝ) (ω : Vec3) (q : ℍ[ℝ]) :
    eulerStep h ω q = q * (1 + (h / 2) • pureQ ω) := by
  rw [eulerStep, mul_add, mul_one, mul_smul_comm, smul_smul]
  congr 2
  ring

theorem normSq_one_add (c : ℝ) (ω : Vec3) :
    normSq (1 + c • pureQ ω) = 1 + c ^ 2 * (ω ⬝ᵥ ω) := by
  rw [normSq_def']
  simp [pureQ, dotProduct, Fin.sum_univ_three]
  ring

/-- **Euler's step makes the quaternion longer.** -/
theorem normSq_eulerStep (h : ℝ) (ω : Vec3) (q : ℍ[ℝ]) :
    normSq (eulerStep h ω q) = normSq q * (1 + h ^ 2 / 4 * (ω ⬝ᵥ ω)) := by
  rw [eulerStep_eq, map_mul, normSq_one_add]
  ring

/-- Euler's step, then normalised. -/
noncomputable def normStep (h : ℝ) (ω : Vec3) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  (√(normSq (eulerStep h ω q)))⁻¹ • eulerStep h ω q

theorem normStep_unit (h : ℝ) (ω : Vec3) {q : ℍ[ℝ]} (hq : normSq q = 1) :
    normSq (normStep h ω q) = 1 := by
  have h1 : 0 < normSq (eulerStep h ω q) := by
    rw [normSq_eulerStep, hq]
    have := dot_self_nonneg ω
    positivity
  rw [normStep, normSq_smul, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']

/-- The turn by the angle `θ` about the unit vector `n`, as a quaternion. -/
noncomputable def turn (n : Vec3) (θ : ℝ) : ℍ[ℝ] :=
  (Real.cos (θ / 2) : ℍ[ℝ]) + Real.sin (θ / 2) • pureQ n

theorem turn_unit {n : Vec3} (hn : n ⬝ᵥ n = 1) (θ : ℝ) : normSq (turn n θ) = 1 := by
  rw [turn, normSq_def']
  simp only [dotProduct, Fin.sum_univ_three] at hn
  simp [pureQ]
  have := Real.sin_sq_add_cos_sq (θ / 2)
  linear_combination this + Real.sin (θ / 2) ^ 2 * hn

/-- **The normalised Euler step is an exact turn by a slightly smaller angle.** The angular velocity
is `s n` with a unit vector `n`. -/
theorem normStep_eq_turn (h s : ℝ) {n : Vec3} (hn : n ⬝ᵥ n = 1) {q : ℍ[ℝ]} (hq : normSq q = 1) :
    normStep h (s • n) q = q * turn n (2 * Real.arctan (h * s / 2)) := by
  have h1 : normSq (eulerStep h (s • n) q) = 1 + (h * s / 2) ^ 2 := by
    rw [normSq_eulerStep, hq, smul_dotProduct, dotProduct_smul, hn]
    simp only [smul_eq_mul]
    ring
  have hp : pureQ (s • n) = s • pureQ n := by ext <;> simp [pureQ]
  rw [normStep, h1, eulerStep_eq, turn, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.cos_arctan,
    Real.sin_arctan, ← mul_smul_comm, hp, smul_add, smul_smul, smul_smul]
  congr 2
  · rw [← one_div]
    generalize 1 / √(1 + (h * s / 2) ^ 2) = c
    ext <;> simp
  · congr 1
    rw [div_eq_inv_mul]
    ring

/-- `x - x³ / 3 ≤ arctan x ≤ x` for `x ≥ 0`. -/
theorem arctan_bounds {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x ∧ Real.arctan x ≤ x := by
  have d1 : ∀ y, HasDerivAt (fun y => Real.arctan y - (y - y ^ 3 / 3)) (1 / (1 + y ^ 2) - (1 - y ^ 2)) y :=
    fun y => ((Real.hasDerivAt_arctan y).sub ((hasDerivAt_id y).sub
      ((hasDerivAt_pow 3 y).div_const 3))).congr_deriv (by simp)
  have d2 : ∀ y, HasDerivAt (fun y => y - Real.arctan y) (1 - 1 / (1 + y ^ 2)) y :=
    fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
  have m1 := monotone_of_deriv_nonneg (fun y => (d1 y).differentiableAt) fun y => by
    rw [(d1 y).deriv, sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y ^ 2)]
  have m2 := monotone_of_deriv_nonneg (fun y => (d2 y).differentiableAt) fun y => by
    rw [(d2 y).deriv, sub_nonneg, div_le_one (by positivity)]
    nlinarith [sq_nonneg y]
  have e1 := m1 hx
  have e2 := m2 hx
  simp at e1 e2
  constructor <;> linarith

/-- **The angle lost in one step** is at most `θ³ / 12`. -/
theorem angle_error_le {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ θ - 2 * Real.arctan (θ / 2) ∧ θ - 2 * Real.arctan (θ / 2) ≤ θ ^ 3 / 12 := by
  obtain ⟨h1, h2⟩ := arctan_bounds (div_nonneg hθ zero_le_two)
  constructor <;> linarith [show (θ / 2) ^ 3 / 3 = θ ^ 3 / 24 by ring]

/-- **Constant angular velocity** `s n`: turning by `s t` solves the kinematic equation. -/
theorem hasDerivAt_turn {n : Vec3} (hn : n ⬝ᵥ n = 1) (q₀ : ℍ[ℝ]) (s t : ℝ) :
    HasDerivAt (fun t => q₀ * turn n (s * t))
      ((1 / 2 : ℝ) • (q₀ * turn n (s * t) * pureQ (s • n))) t := by
  have ha : HasDerivAt (fun t : ℝ => s * t / 2) (s / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul s).div_const 2
  have hc : HasDerivAt (fun t : ℝ => (Real.cos (s * t / 2) : ℍ[ℝ]))
      ((-Real.sin (s * t / 2) * (s / 2) : ℝ) : ℍ[ℝ]) t := by
    have := ha.cos.smul_const (1 : ℍ[ℝ])
    simpa [Algebra.smul_def] using this
  have h := (hc.add (ha.sin.smul_const (pureQ n))).const_mul q₀
  refine h.congr_deriv ?_
  have hnn : pureQ n * pureQ n = ((-1 : ℝ) : ℍ[ℝ]) := by
    simp only [dotProduct, Fin.sum_univ_three] at hn
    ext <;> simp [pureQ] <;> linarith
  have hp : pureQ (s • n) = s • pureQ n := by ext <;> simp [pureQ]
  rw [hp, turn, mul_assoc, ← mul_smul_comm]
  congr 1
  rw [add_mul, smul_mul_assoc, mul_smul_comm, mul_smul_comm, hnn]
  generalize Real.sin (s * t / 2) = S
  generalize Real.cos (s * t / 2) = C
  generalize hk : s / 2 = k
  have hs : s = 2 * k := by linarith
  rw [hs]
  ext <;> simp [pureQ] <;> ring

/-- **Steps by unit quaternions never leave the rotations.** -/
theorem iterate_isRot {q : ℕ → ℍ[ℝ]} {δ : ℕ → ℍ[ℝ]} (h0 : normSq (q 0) = 1)
    (hδ : ∀ n, normSq (δ n) = 1) (hq : ∀ n, q (n + 1) = q n * δ n) (n : ℕ) :
    normSq (q n) = 1 ∧ IsRot (quatRot (q n)) := by
  have h : normSq (q n) = 1 := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hq, map_mul, ih, hδ, one_mul]
  exact ⟨h, Matrix.mem_specialOrthogonalGroup_iff.mp (quatRot_mem_SO3 h)⟩

/-! ## Position under constant acceleration -/

section Position
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One step for position and velocity: first the velocity, then the position with the new one. -/
def semiImplicitStep (h : ℝ) (a : E) (x : E × E) : E × E :=
  (x.1 + h • (x.2 + h • a), x.2 + h • a)

/-- One step of Euler's method: the position with the old velocity. -/
def explicitStep (h : ℝ) (a : E) (x : E × E) : E × E := (x.1 + h • x.2, x.2 + h • a)

/-- **Semi-implicit Euler**: ahead of `p + T v + T² a / 2` by `T h a / 2`, with `T = n h`. -/
theorem semiImplicit_eq (h : ℝ) (a p v : E) (n : ℕ) :
    (semiImplicitStep h a)^[n] (p, v) =
      (p + (n * h) • v + ((n * h) ^ 2 / 2) • a + (n * h * h / 2) • a, v + (n * h) • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, semiImplicitStep]
    push_cast
    refine Prod.ext ?_ ?_ <;> simp only <;> module

/-- **Euler's method**: behind by the same amount. -/
theorem explicit_eq (h : ℝ) (a p v : E) (n : ℕ) :
    (explicitStep h a)^[n] (p, v) =
      (p + (n * h) • v + ((n * h) ^ 2 / 2) • a - (n * h * h / 2) • a, v + (n * h) • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, explicitStep]
    push_cast
    refine Prod.ext ?_ ?_ <;> simp only <;> module

end Position

/-! ## Energy and angular momentum of a free body -/

variable {J : Mat3} {ω α : Vec3} {h : ℝ}

/-- **Energy of Euler's step for a free body**: it grows by `h² α · J α / 2`, where
`J α = -ω × J ω`. -/
theorem free_step_energy (hJ : Jᵀ = J) (hα : J *ᵥ α = -(ω ⨯₃ (J *ᵥ ω))) :
    (ω + h • α) ⬝ᵥ J *ᵥ (ω + h • α) = ω ⬝ᵥ J *ᵥ ω + h ^ 2 * (α ⬝ᵥ J *ᵥ α) := by
  have h1 : ω ⬝ᵥ J *ᵥ α = 0 := by rw [hα, dotProduct_neg, gyroscopic_no_work, neg_zero]
  have h2 : α ⬝ᵥ J *ᵥ ω = 0 := by rw [dot_mulVec_symm hJ, h1]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, h1, h2, smul_eq_mul]
  ring

/-- The energy never falls. -/
theorem free_step_energy_ge (hJ : J.PosSemidef) (hα : J *ᵥ α = -(ω ⨯₃ (J *ᵥ ω))) :
    ω ⬝ᵥ J *ᵥ ω ≤ (ω + h • α) ⬝ᵥ J *ᵥ (ω + h • α) := by
  have hJt : Jᵀ = J := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hJ.isHermitian.eq
  have h1 := hJ.dotProduct_mulVec_nonneg α
  rw [star_trivial] at h1
  rw [free_step_energy hJt hα]
  nlinarith [mul_nonneg (sq_nonneg h) h1]

/-- **The length of the angular momentum** grows as well. The orientation does not matter for it. -/
theorem free_step_angularMomentum (hα : J *ᵥ α = -(ω ⨯₃ (J *ᵥ ω))) :
    (J *ᵥ (ω + h • α)) ⬝ᵥ (J *ᵥ (ω + h • α)) =
      (J *ᵥ ω) ⬝ᵥ (J *ᵥ ω) + h ^ 2 * ((ω ⨯₃ (J *ᵥ ω)) ⬝ᵥ (ω ⨯₃ (J *ᵥ ω))) := by
  have h1 : (J *ᵥ ω) ⬝ᵥ (ω ⨯₃ (J *ᵥ ω)) = 0 := dot_cross_right ω (J *ᵥ ω)
  have h2 : (ω ⨯₃ (J *ᵥ ω)) ⬝ᵥ (J *ᵥ ω) = 0 := by rw [dotProduct_comm, h1]
  simp only [mulVec_add, mulVec_smul, hα, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, dotProduct_neg, neg_dotProduct, h1, h2, smul_eq_mul]
  ring

/-! ## Accuracy -/

section Accuracy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The local error of Euler's step** is of second order: `M` is a Lipschitz constant of the
velocity in time. -/
theorem local_error_le {x x' : ℝ → E} (hx : ∀ t, HasDerivAt x (x' t) t) {M : ℝ}
    (hM : ∀ s t, ‖x' s - x' t‖ ≤ M * |s - t|) {t h : ℝ} (hh : 0 ≤ h) :
    ‖x (t + h) - (x t + h • x' t)‖ ≤ M * h ^ 2 := by
  have h1 : ∀ s ∈ Set.Icc t (t + h), HasDerivWithinAt (fun s => x s - (s - t) • x' t)
      (x' s - x' t) (Set.Icc t (t + h)) s := fun s _ => by
    have := (hx s).fun_sub (((hasDerivAt_id s).sub_const t).smul_const (x' t))
    simpa using this.hasDerivWithinAt
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hM 1 0)
  have h2 := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M * h) h1
    (fun s hs => (hM s t).trans (by
      gcongr; rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]))
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero, Real.norm_of_nonneg hh] at h2
  calc _ = ‖x (t + h) - h • x' t - x t‖ := by congr 1; abel
    _ ≤ _ := h2.trans_eq (by ring)

omit [NormedSpace ℝ E] in
/-- **From the local to the global error**, for any one-step method `Φ`. `x n` are the exact
values and `y n` the computed ones. -/
theorem global_error_le {Φ : E → E} {x y : ℕ → E} {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hΦ : ∀ n, ‖Φ (x n) - Φ (y n)‖ ≤ (1 + a) * ‖x n - y n‖) (hx : ∀ n, ‖x (n + 1) - Φ (x n)‖ ≤ ε)
    (hy : ∀ n, y (n + 1) = Φ (y n)) (h0 : x 0 = y 0) (n : ℕ) :
    ‖x n - y n‖ ≤ ε / a * (Real.exp (n * a) - 1) := by
  have h1 : ‖x n - y n‖ ≤ ε / a * ((1 + a) ^ n - 1) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      calc ‖x (n + 1) - y (n + 1)‖ = ‖(x (n + 1) - Φ (x n)) + (Φ (x n) - Φ (y n))‖ := by
            rw [hy, sub_add_sub_cancel]
        _ ≤ ε + (1 + a) * (ε / a * ((1 + a) ^ n - 1)) :=
            (norm_add_le _ _).trans (add_le_add (hx n) ((hΦ n).trans (by gcongr)))
        _ = _ := by field_simp; ring
  refine h1.trans ?_
  have h2 : (1 + a) ^ n ≤ Real.exp (n * a) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp a]) n
  gcongr

/-- **Euler's method converges** with first order for an equation `x' = F x` that is
Lipschitz on a set `K` containing the exact and the computed values. (The equation of a free body is
quadratic in `ω`, hence Lipschitz on bounded sets only.) -/
theorem euler_converges {F : E → E} {K : Set E} {L M h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (hF : ∀ u ∈ K, ∀ v ∈ K, ‖F u - F v‖ ≤ L * ‖u - v‖) {x : ℝ → E} (hxK : ∀ t, x t ∈ K)
    (hx : ∀ t, HasDerivAt x (F (x t)) t)
    (hM : ∀ s t, ‖F (x s) - F (x t)‖ ≤ M * |s - t|) {y : ℕ → E} (hyK : ∀ n, y n ∈ K)
    (h0 : y 0 = x 0) (hy : ∀ n, y (n + 1) = y n + h • F (y n)) (n : ℕ) :
    ‖x (n * h) - y n‖ ≤ M * h / L * (Real.exp (n * (h * L)) - 1) := by
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hM 1 0)
  have e := global_error_le (Φ := fun u => u + h • F u) (x := fun n : ℕ => x (n * h)) (y := y)
    (a := h * L) (ε := M * h ^ 2) (by positivity) (by positivity) (fun n => ?_) (fun n => ?_) hy
    (by simp [h0]) n
  · refine e.trans_eq ?_
    congr 1
    field_simp
  · calc _ = ‖(x (n * h) - y n) + h • (F (x (n * h)) - F (y n))‖ := by congr 1; module
      _ ≤ ‖x (n * h) - y n‖ + h * (L * ‖x (n * h) - y n‖) := (norm_add_le _ _).trans (by
          rw [norm_smul, Real.norm_of_nonneg hh.le]; gcongr; exact hF _ (hxK _) _ (hyK _))
      _ = _ := by ring
  · have := local_error_le hx hM (t := n * h) hh.le
    push_cast
    rwa [add_mul, one_mul]

end Accuracy

end RigidBodyDynamics
