/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanComputationalGeometry.Space3D.Rotation
import Mathlib

/-!
# Kinematics of a rigid body

`R` takes body coordinates to world coordinates, and the angular velocity `ω` is measured in the
body. A point fixed to the body at `r` is at `p + R r` in the world.

* `hat ω`: the skew matrix with `hat ω v = ω × v`; `hat_conj`: `hat (R ω) = R (hat ω) Rᵀ`.
* `exists_unique_bodyRate`: **every differentiable motion in `SO(3)` has exactly one angular
  velocity**: `R' = R (hat ω)`.
* `hasDerivAt_rotate`: the transport theorem `(R u)' = R (ω × u + u')`; from it the velocity and
  acceleration of a point of the body (`velocity_of_point`, `acceleration_of_point`) and of a point
  that moves in it, with the Coriolis term (`acceleration_of_moving_point`).
* `bodyRate_world_change`, `bodyRate_body_change`: another world frame changes nothing, another body
  frame turns `ω`.
* `hasDerivAt_quatRot`: `q' = ½ q ω` for the quaternion is `R' = R (hat ω)` for its rotation, and
  `normSq_const`: keeps the norm.
-/

namespace RigidBodyDynamics

open Matrix ComputationalGeometry.Camera

/-- 3 × 3 matrices. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- `R` is a proper rotation. -/
def IsRot (R : Mat3) : Prop := R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ R.det = 1

theorem IsRot.transpose_mul {R : Mat3} (hR : IsRot R) : Rᵀ * R = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1

theorem IsRot.mul_transpose {R : Mat3} (hR : IsRot R) : R * Rᵀ = 1 :=
  mul_eq_one_comm.mp hR.transpose_mul

theorem IsRot.mul {R S : Mat3} (hR : IsRot R) (hS : IsRot S) : IsRot (R * S) :=
  ⟨mul_mem hR.1 hS.1, by rw [det_mul, hR.2, hS.2, mul_one]⟩

theorem isRot_one : IsRot 1 := ⟨one_mem _, det_one⟩

/-- Rotations preserve the dot product. -/
theorem IsRot.dot {R : Mat3} (hR : IsRot R) (u v : Vec3) : (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v :=
  dot_orthogonal hR.1 u v

/-- Rotations preserve the cross product. -/
theorem IsRot.mulVec_cross {R : Mat3} (hR : IsRot R) (u v : Vec3) :
    R *ᵥ (u ⨯₃ v) = (R *ᵥ u) ⨯₃ (R *ᵥ v) := by
  have h : ∀ w : Vec3, w ⬝ᵥ (Rᵀ *ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v))) = w ⬝ᵥ (u ⨯₃ v) := fun w => by
    have h1 := orient3d_linear R w u v
    rw [hR.2, one_mul] at h1
    rw [← h1, dotProduct_mulVec, vecMul_transpose]
  have h2 : Rᵀ *ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v)) = u ⨯₃ v := dotProduct_eq _ _ fun w => by
    rw [dotProduct_comm, h w, dotProduct_comm]
  rw [← h2, mulVec_mulVec, hR.mul_transpose, one_mulVec]

/-! ## The skew matrix of a vector -/

/-- The matrix of `v ↦ ω × v`. -/
def hat (ω : Vec3) : Mat3 := !![0, -ω 2, ω 1; ω 2, 0, -ω 0; -ω 1, ω 0, 0]

theorem hat_mulVec (ω v : Vec3) : hat ω *ᵥ v = ω ⨯₃ v := by
  ext i; fin_cases i <;> simp [hat, mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

theorem hat_transpose (ω : Vec3) : (hat ω)ᵀ = -hat ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat]

theorem hat_injective : Function.Injective hat := fun a b h => by
  have h0 := congrFun (congrFun h 2) 1
  have h1 := congrFun (congrFun h 0) 2
  have h2 := congrFun (congrFun h 1) 0
  ext i; fin_cases i
  · simpa [hat] using h0
  · simpa [hat] using h1
  · simpa [hat] using h2

/-- Every skew matrix belongs to a vector. -/
theorem exists_hat {A : Mat3} (h : Aᵀ = -A) : ∃ ω, A = hat ω := by
  have e : ∀ i j, A j i = -A i j := fun i j => congrFun (congrFun h i) j
  refine ⟨![A 2 1, A 0 2, A 1 0], ?_⟩
  have d : ∀ i, A i i = 0 := fun i => by linarith [e i i]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat, d] <;> linarith [e 0 1, e 0 2, e 1 2]

/-- Matrices that act alike are equal. -/
theorem ext_mulVec {A B : Mat3} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.mulVec_injective (funext h)

/-- **The angular velocity in the world** is `R ω`. -/
theorem hat_conj {R : Mat3} (hR : IsRot R) (ω : Vec3) : hat (R *ᵥ ω) = R * hat ω * Rᵀ := by
  refine ext_mulVec fun v => ?_
  rw [hat_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hat_mulVec, hR.mulVec_cross, mulVec_mulVec,
    hR.mul_transpose, one_mulVec]

/-! ## Derivatives -/

variable {R S : ℝ → Mat3} {R' : Mat3} {u p : ℝ → Vec3} {u' ω : Vec3} {t : ℝ}

/-- A constant matrix. -/
theorem hasDerivAt_constMat (t : ℝ) (A : Mat3) : HasDerivAt (fun _ : ℝ => A) 0 t :=
  hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mpr fun _ => hasDerivAt_const _ _

theorem unique_mat {R'' : Mat3} (h : HasDerivAt R R' t) (h' : HasDerivAt R R'' t) : R' = R'' := by
  ext i j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j).unique
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp h' i) j)

/-- The product rule for a matrix acting on a vector. -/
theorem hasDerivAt_mulVec (hR : HasDerivAt R R' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => R s *ᵥ u s) (R' *ᵥ u t + R t *ᵥ u') t := by
  have h1 : ∀ i j, HasDerivAt (fun s => R s i j) (R' i j) t := fun i j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hR i) j
  refine hasDerivAt_pi.mpr fun i => ?_
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (h1 i j).mul (hasDerivAt_pi.mp hu j)).congr_deriv ?_
  simp [mulVec, dotProduct, Finset.sum_add_distrib]

theorem hasDerivAt_mul {S' : Mat3} (hR : HasDerivAt R R' t) (hS : HasDerivAt S S' t) :
    HasDerivAt (fun s => R s * S s) (R' * S t + R t * S') t := by
  have h1 : ∀ i j, HasDerivAt (fun s => R s i j) (R' i j) t := fun i j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hR i) j
  have h2 : ∀ i j, HasDerivAt (fun s => S s i j) (S' i j) t := fun i j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hS i) j
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun k => ?_
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (h1 i j).mul (h2 j k)).congr_deriv ?_
  simp [Matrix.mul_apply, Finset.sum_add_distrib]

theorem hasDerivAt_transpose (hR : HasDerivAt R R' t) : HasDerivAt (fun s => (R s)ᵀ) R'ᵀ t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hR j) i

theorem hasDerivAt_dot {a b : ℝ → Vec3} {a' b' : Vec3} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s => a s ⬝ᵥ b s) (a' ⬝ᵥ b t + a t ⬝ᵥ b') t := by
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (hasDerivAt_pi.mp ha j).mul (hasDerivAt_pi.mp hb j)).congr_deriv ?_
  simp [dotProduct, Finset.sum_add_distrib]

theorem hasDerivAt_cross {a b : ℝ → Vec3} {a' b' : Vec3} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s => a s ⨯₃ b s) (a' ⨯₃ b t + a t ⨯₃ b') t := by
  have h1 := hasDerivAt_pi.mp ha
  have h2 := hasDerivAt_pi.mp hb
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · refine (((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun s => ?_) <;> simp [cross_apply]; ring
  · refine (((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun s => ?_) <;> simp [cross_apply]; ring
  · refine (((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun s => ?_) <;> simp [cross_apply]; ring

/-- **Angular velocity exists and is unique** for every differentiable rotation. -/
theorem exists_unique_bodyRate (hrot : ∀ s, IsRot (R s)) (hR : HasDerivAt R R' t) :
    ∃! ω, R' = R t * hat ω := by
  have h1 := hasDerivAt_mul (hasDerivAt_transpose hR) hR
  have h2 : HasDerivAt (fun s => (R s)ᵀ * R s) 0 t := by
    simp only [fun s => (hrot s).transpose_mul]; exact hasDerivAt_constMat _ _
  have h3 := unique_mat h1 h2
  obtain ⟨ω, hω⟩ := exists_hat (A := (R t)ᵀ * R') (by
    rw [transpose_mul, transpose_transpose]; exact eq_neg_of_add_eq_zero_left h3)
  refine ⟨ω, ?_, fun ω' h' => hat_injective ?_⟩
  · change R' = R t * hat ω
    rw [← hω, ← Matrix.mul_assoc, (hrot t).mul_transpose, Matrix.one_mul]
  · rw [← hω, show R' = R t * hat ω' from h', ← Matrix.mul_assoc, (hrot t).transpose_mul,
      Matrix.one_mul]

/-- **The transport theorem**: differentiating a vector given in the turning body. -/
theorem hasDerivAt_rotate (hR : HasDerivAt R (R t * hat ω) t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => R s *ᵥ u s) (R t *ᵥ (ω ⨯₃ u t + u')) t := by
  refine (hasDerivAt_mulVec hR hu).congr_deriv ?_
  rw [← mulVec_mulVec, hat_mulVec, ← mulVec_add]

/-- **Velocity of a point of the body**: `v + R (ω × r)`. -/
theorem velocity_of_point {v : Vec3} (hR : HasDerivAt R (R t * hat ω) t) (hp : HasDerivAt p v t)
    (r : Vec3) : HasDerivAt (fun s => p s + R s *ᵥ r) (v + R t *ᵥ (ω ⨯₃ r)) t := by
  exact (hp.fun_add (hasDerivAt_rotate hR (hasDerivAt_const t r))).congr_deriv (by simp)

/-- **Velocity of a point that moves in the body.** -/
theorem velocity_of_moving_point {v : Vec3} {r : ℝ → Vec3} {r' : Vec3}
    (hR : HasDerivAt R (R t * hat ω) t) (hp : HasDerivAt p v t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun s => p s + R s *ᵥ r s) (v + R t *ᵥ (ω ⨯₃ r t + r')) t :=
  hp.fun_add (hasDerivAt_rotate hR hr)

/-- **Acceleration of a point that moves in the body**: with the angular acceleration, the
centripetal and the Coriolis term. -/
theorem acceleration_of_moving_point {w : ℝ → Vec3} {v r r' : ℝ → Vec3} {a α r'' : Vec3}
    (hR : HasDerivAt R (R t * hat (w t)) t) (hv : HasDerivAt v a t) (hw : HasDerivAt w α t)
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' r'' t) :
    HasDerivAt (fun s => v s + R s *ᵥ (w s ⨯₃ r s + r' s))
      (a + R t *ᵥ (α ⨯₃ r t + w t ⨯₃ (w t ⨯₃ r t) + (2 : ℝ) • (w t ⨯₃ r' t) + r'')) t := by
  refine (hv.fun_add (hasDerivAt_rotate hR ((hasDerivAt_cross hw hr).fun_add hr'))).congr_deriv ?_
  congr 2
  rw [map_add, two_smul]
  abel

/-- **Acceleration of a point of the body**: `a + R (α × r + ω × (ω × r))`. -/
theorem acceleration_of_point {w : ℝ → Vec3} {v : ℝ → Vec3} {a α : Vec3}
    (hR : HasDerivAt R (R t * hat (w t)) t) (hv : HasDerivAt v a t) (hw : HasDerivAt w α t)
    (r : Vec3) : HasDerivAt (fun s => v s + R s *ᵥ (w s ⨯₃ r))
      (a + R t *ᵥ (α ⨯₃ r + w t ⨯₃ (w t ⨯₃ r))) t := by
  have h := acceleration_of_moving_point hR hv hw (hasDerivAt_const t r)
    (r' := fun _ => 0) (hasDerivAt_const t 0)
  simpa using h

/-- **Another world frame** leaves the angular velocity of the body as it is. -/
theorem bodyRate_world_change (hR : HasDerivAt R (R t * hat ω) t) (Q : Mat3) :
    HasDerivAt (fun s => Q * R s) (Q * R t * hat ω) t := by
  have h := hasDerivAt_mul (hasDerivAt_constMat t Q) hR
  rwa [Matrix.zero_mul, zero_add, ← Matrix.mul_assoc] at h

/-- **Another body frame** `R Q` has the angular velocity `Qᵀ ω`. -/
theorem bodyRate_body_change (hR : HasDerivAt R (R t * hat ω) t) {Q : Mat3} (hQ : IsRot Q) :
    HasDerivAt (fun s => R s * Q) (R t * Q * hat (Qᵀ *ᵥ ω)) t := by
  have h := hasDerivAt_mul hR (hasDerivAt_constMat t Q)
  have hQt : IsRot Qᵀ := ⟨by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mem hQ.1, by rw [det_transpose, hQ.2]⟩
  have e : R t * Q * hat (Qᵀ *ᵥ ω) = R t * hat ω * Q + R t * 0 := by
    rw [hat_conj hQt, transpose_transpose, Matrix.mul_zero, add_zero]
    calc _ = R t * ((Q * Qᵀ) * hat ω) * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ.mul_transpose, Matrix.one_mul]
  rw [e]
  exact h

/-! ## Quaternions -/

open Quaternion

theorem hasDerivAt_quaternion {q : ℝ → ℍ[ℝ]} {q' : ℍ[ℝ]} (h : HasDerivAt q q' t) :
    HasDerivAt (fun s => (q s).re) q'.re t ∧ HasDerivAt (fun s => (q s).imI) q'.imI t ∧
      HasDerivAt (fun s => (q s).imJ) q'.imJ t ∧ HasDerivAt (fun s => (q s).imK) q'.imK t := by
  have key : ∀ f : ℍ[ℝ] →ₗ[ℝ] ℝ, HasDerivAt (fun s => f (q s)) (f q') t := fun f =>
    (LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨key (QuaternionAlgebra.reₗ _ _ _), key (QuaternionAlgebra.imIₗ _ _ _),
    key (QuaternionAlgebra.imJₗ _ _ _), key (QuaternionAlgebra.imKₗ _ _ _)⟩

/-- **The kinematic equation of the quaternion is that of the rotation matrix.** -/
theorem hasDerivAt_quatRot {q : ℝ → ℍ[ℝ]} (h : HasDerivAt q ((1 / 2 : ℝ) • (q t * pureQ ω)) t) :
    HasDerivAt (fun s => quatRot (q s)) (quatRot (q t) * hat ω) t := by
  obtain ⟨h0, h1, h2, h3⟩ := hasDerivAt_quaternion h
  have s := fun {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' t) => hf.fun_pow 2
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact ((((s h0).fun_add (s h1)).fun_sub (s h2)).fun_sub (s h3)).congr_deriv (by
      simp [quatRot, hat, pureQ, Matrix.mul_apply, Fin.sum_univ_three]; ring)
  · exact (((h1.fun_mul h2).fun_sub (h0.fun_mul h3)).const_mul 2).congr_deriv (by
      simp [quatRot, hat, pureQ, Matrix.mul_apply, Fin.sum_univ_three]; ring)
  · exact (((h1.fun_mul h3).fun_add (h0.fun_mul h2)).const_mul 2).congr_deriv (by
      simp [quatRot, hat, pureQ, Matrix.mul_apply, Fin.sum_univ_three]; ring)
  · exact (((h1.fun_mul h2).fun_add (h0.fun_mul h3)).const_mul 2).congr_deriv (by
      simp [quatRot, hat, pureQ, Matrix.mul_apply, Fin.sum_univ_three]; ring)
  · exact ((((s h0).fun_sub (s h1)).fun_add (s h2)).fun_sub (s h3)).congr_deriv (by
      simp [quatRot, hat, pureQ, Matrix.mul_apply, Fin.sum_univ_three]; ring)
  · exact (((h2.fun_mul h3).fun_sub (h0.fun_mul h1)).const_mul 2).congr_deriv (by
      simp [quatRot, hat, pureQ, Matrix.mul_apply, Fin.sum_univ_three]; ring)
  · exact (((h1.fun_mul h3).fun_sub (h0.fun_mul h2)).const_mul 2).congr_deriv (by
      simp [quatRot, hat, pureQ, Matrix.mul_apply, Fin.sum_univ_three]; ring)
  · exact (((h2.fun_mul h3).fun_add (h0.fun_mul h1)).const_mul 2).congr_deriv (by
      simp [quatRot, hat, pureQ, Matrix.mul_apply, Fin.sum_univ_three]; ring)
  · exact ((((s h0).fun_sub (s h1)).fun_sub (s h2)).fun_add (s h3)).congr_deriv (by
      simp [quatRot, hat, pureQ, Matrix.mul_apply, Fin.sum_univ_three]; ring)

/-- **The exact motion keeps the quaternion a unit quaternion**, for any angular velocity. -/
theorem normSq_const {q : ℝ → ℍ[ℝ]} {w : ℝ → Vec3}
    (h : ∀ t, HasDerivAt q ((1 / 2 : ℝ) • (q t * pureQ (w t))) t) (s t : ℝ) :
    normSq (q s) = normSq (q t) := by
  have hd : ∀ t, HasDerivAt (fun s => normSq (q s)) 0 t := fun t => by
    obtain ⟨h0, h1, h2, h3⟩ := hasDerivAt_quaternion (h t)
    simp only [normSq_def']
    exact ((((h0.fun_pow 2).fun_add (h1.fun_pow 2)).fun_add (h2.fun_pow 2)).fun_add
      (h3.fun_pow 2)).congr_deriv (by simp [pureQ]; ring)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

end RigidBodyDynamics
