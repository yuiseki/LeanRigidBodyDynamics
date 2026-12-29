/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanRigidBodyDynamics.Inertia

/-!
# The Newton–Euler equations

`p, v` are the position and velocity of the centre of mass in the world, `R` the orientation,
`ω` the angular velocity in the body, `f, τ` the force and the torque in the body, `g` gravity:

`p' = v`, `m v' = m g + R f`, `R' = R (hat ω)`, `J ω' = τ - ω × J ω`.

* `Solves`: these equations, for a given motion.
* `Solves.momentum`, `Solves.angularMomentum`: the momentum changes by the force and the angular
  momentum `R J ω` (about the centre of mass, in the world) by the torque `R τ`.
* `Solves.energy`: kinetic and potential energy change by the power `R f · v + τ · ω`.
* `Solves.angularMomentum_const`, `Solves.momentum_const`, `Solves.energy_const`: what is conserved.
* `gyroscopic_no_work`: the term `ω × J ω` does no work.

That solutions exist is not proved; the statements are about every solution.
-/

namespace RigidBodyDynamics

open Matrix ComputationalGeometry.Camera

/-- A motion that solves the Newton–Euler equations at all times. `a` and `α` are the acceleration
and the angular acceleration. -/
structure Solves (m : ℝ) (J : Mat3) (g : Vec3) (f τ : ℝ → Vec3) (p v : ℝ → Vec3) (R : ℝ → Mat3)
    (ω : ℝ → Vec3) (a α : ℝ → Vec3) : Prop where
  isRot : ∀ t, IsRot (R t)
  hp : ∀ t, HasDerivAt p (v t) t
  hv : ∀ t, HasDerivAt v (a t) t
  hR : ∀ t, HasDerivAt R (R t * hat (ω t)) t
  hω : ∀ t, HasDerivAt ω (α t) t
  newton : ∀ t, m • a t = m • g + R t *ᵥ f t
  euler : ∀ t, J *ᵥ α t = τ t - ω t ⨯₃ (J *ᵥ ω t)

/-- The kinetic energy. -/
noncomputable def kinetic (m : ℝ) (J : Mat3) (v ω : Vec3) : ℝ :=
  m / 2 * (v ⬝ᵥ v) + ω ⬝ᵥ J *ᵥ ω / 2

theorem dot_cross_left (a b : Vec3) : a ⬝ᵥ (a ⨯₃ b) = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring

theorem dot_cross_right (a b : Vec3) : b ⬝ᵥ (a ⨯₃ b) = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring

/-- **The gyroscopic term does no work.** -/
theorem gyroscopic_no_work (J : Mat3) (ω : Vec3) : ω ⬝ᵥ (ω ⨯₃ (J *ᵥ ω)) = 0 :=
  dot_cross_left ω (J *ᵥ ω)

theorem dot_mulVec_symm {J : Mat3} (hJ : Jᵀ = J) (a b : Vec3) : a ⬝ᵥ J *ᵥ b = b ⬝ᵥ J *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hJ, dotProduct_comm]

theorem const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    (h : ∀ t, HasDerivAt F 0 t) (s t : ℝ) : F s = F t :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s t

namespace Solves

variable {m : ℝ} {J : Mat3} {g : Vec3} {f τ p v ω a α : ℝ → Vec3} {R : ℝ → Mat3}
  (h : Solves m J g f τ p v R ω a α)
include h

/-- **The momentum changes by the force.** -/
theorem momentum (t : ℝ) : HasDerivAt (fun s => m • v s) (m • g + R t *ᵥ f t) t :=
  h.newton t ▸ (h.hv t).const_smul m

/-- **The angular momentum changes by the torque.** -/
theorem angularMomentum (t : ℝ) :
    HasDerivAt (fun s => R s *ᵥ (J *ᵥ ω s)) (R t *ᵥ τ t) t := by
  have h1 : HasDerivAt (fun s => J *ᵥ ω s) (J *ᵥ α t) t := by
    simpa using hasDerivAt_mulVec (hasDerivAt_constMat t J) (h.hω t)
  refine (hasDerivAt_rotate (h.hR t) h1).congr_deriv ?_
  rw [h.euler, add_sub_cancel]

/-- The angular momentum about the origin of the world. -/
theorem angularMomentum_world (t : ℝ) :
    HasDerivAt (fun s => p s ⨯₃ (m • v s) + R s *ᵥ (J *ᵥ ω s))
      (p t ⨯₃ (m • g + R t *ᵥ f t) + R t *ᵥ τ t) t := by
  refine ((hasDerivAt_cross (h.hp t) (h.momentum t)).add (h.angularMomentum t)).congr_deriv ?_
  simp [cross_self]

/-- **The kinetic energy changes by the power of the forces.** -/
theorem kinetic_deriv (hJ : Jᵀ = J) (t : ℝ) : HasDerivAt (fun s => kinetic m J (v s) (ω s))
    ((m • g + R t *ᵥ f t) ⬝ᵥ v t + τ t ⬝ᵥ ω t) t := by
  have h1 : HasDerivAt (fun s => J *ᵥ ω s) (J *ᵥ α t) t := by
    simpa using hasDerivAt_mulVec (hasDerivAt_constMat t J) (h.hω t)
  refine (((hasDerivAt_dot (h.hv t) (h.hv t)).const_mul (m / 2)).add
    ((hasDerivAt_dot (h.hω t) h1).div_const 2)).congr_deriv ?_
  rw [← h.newton, dot_mulVec_symm hJ (α t), h.euler, dotProduct_sub, gyroscopic_no_work,
    smul_dotProduct, dotProduct_comm (v t), dotProduct_comm (τ t), smul_eq_mul]
  ring

/-- **The total energy** changes only by the force and torque other than gravity. -/
theorem energy (hJ : Jᵀ = J) (t : ℝ) :
    HasDerivAt (fun s => kinetic m J (v s) (ω s) - m * (g ⬝ᵥ p s))
      ((R t *ᵥ f t) ⬝ᵥ v t + τ t ⬝ᵥ ω t) t := by
  have h1 := (hasDerivAt_dot (hasDerivAt_const t g) (h.hp t)).const_mul m
  refine ((h.kinetic_deriv hJ t).sub h1).congr_deriv ?_
  rw [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul]
  ring

/-- Without a torque the angular momentum is conserved. -/
theorem angularMomentum_const (hτ : ∀ t, τ t = 0) (s t : ℝ) :
    R s *ᵥ (J *ᵥ ω s) = R t *ᵥ (J *ᵥ ω t) :=
  const_of_hasDerivAt_zero (fun t => (h.angularMomentum t).congr_deriv (by simp [hτ])) s t

/-- Without a force and gravity the momentum is conserved. -/
theorem momentum_const (hf : ∀ t, f t = 0) (hg : g = 0) (s t : ℝ) : m • v s = m • v t :=
  const_of_hasDerivAt_zero (fun t => (h.momentum t).congr_deriv (by simp [hf, hg])) s t

/-- In free flight the energy is conserved. -/
theorem energy_const (hJ : Jᵀ = J) (hf : ∀ t, f t = 0) (hτ : ∀ t, τ t = 0) (s t : ℝ) :
    kinetic m J (v s) (ω s) - m * (g ⬝ᵥ p s) = kinetic m J (v t) (ω t) - m * (g ⬝ᵥ p t) :=
  const_of_hasDerivAt_zero (fun t => (h.energy hJ t).congr_deriv (by simp [hf, hτ])) s t

end Solves

end RigidBodyDynamics
