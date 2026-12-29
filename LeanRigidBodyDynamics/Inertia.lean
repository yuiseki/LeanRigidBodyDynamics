/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanRigidBodyDynamics.Kinematics

/-!
# Mass, inertia, and why the equations of a rigid body are what they are

The body consists of finitely many point masses `m i` at `r i`, in body coordinates.

* `inertia m r`: the inertia tensor `∑ m (|r|² - r rᵀ)`; symmetric, `inertia_posSemidef`,
  and `inertia_posDef_iff`: **positive definite iff the masses do not lie on one line through the
  origin**.
* `inertia_mulVec`: `J ω = ∑ m r × (ω × r)` is the angular momentum.
* `parallel_axis`: the parallel axis theorem, for the whole tensor.
* `kinetic_energy_eq`: `½ M |v|² + ½ ω · J ω` if the origin is the centre of mass.
* `euler_from_particles`: **the moments of the inertial forces of all particles add up to
  `J α + ω × J ω`.** This is Newton's law for the particles turned into Euler's equation.
* `torque_shift`, `power_eq`: forces at different points as one force and one torque.
-/

namespace RigidBodyDynamics

open Matrix ComputationalGeometry.Camera

variable {ι : Type*} [Fintype ι]

/-- The inertia tensor of point masses about the origin. -/
def inertia (m : ι → ℝ) (r : ι → Vec3) : Mat3 :=
  ∑ i, m i • ((r i ⬝ᵥ r i) • (1 : Mat3) - vecMulVec (r i) (r i))

theorem inertia_transpose (m : ι → ℝ) (r : ι → Vec3) : (inertia m r)ᵀ = inertia m r := by
  simp [inertia, transpose_sum, transpose_smul, transpose_sub, transpose_vecMulVec]

/-- `r × (ω × r) = |r|² ω - (r · ω) r`. -/
theorem inertia_one (r ω : Vec3) :
    ((r ⬝ᵥ r) • (1 : Mat3) - vecMulVec r r) *ᵥ ω = r ⨯₃ (ω ⨯₃ r) := by
  ext i; fin_cases i <;>
    simp [sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;>
    ring

/-- **The angular momentum** of the turning body. -/
theorem inertia_mulVec (m : ι → ℝ) (r : ι → Vec3) (ω : Vec3) :
    inertia m r *ᵥ ω = ∑ i, m i • (r i ⨯₃ (ω ⨯₃ r i)) := by
  simp only [inertia, sum_mulVec, smul_mulVec, inertia_one]

/-- `ω · J ω` is the sum of `m |ω × r|²`. -/
theorem dot_inertia (m : ι → ℝ) (r : ι → Vec3) (ω : Vec3) :
    ω ⬝ᵥ inertia m r *ᵥ ω = ∑ i, m i * ((ω ⨯₃ r i) ⬝ᵥ (ω ⨯₃ r i)) := by
  rw [inertia_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  congr 1
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

theorem dot_self_nonneg (v : Vec3) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem inertia_posSemidef {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (r : ι → Vec3) :
    (inertia m r).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, inertia_transpose], fun ω => ?_⟩
  rw [star_trivial, dot_inertia]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (dot_self_nonneg _)

/-- **When the inertia tensor is invertible**: no axis through the origin contains all masses. -/
theorem inertia_posDef_iff {m : ι → ℝ} (hm : ∀ i, 0 < m i) (r : ι → Vec3) :
    (inertia m r).PosDef ↔ ∀ ω : Vec3, ω ≠ 0 → ∃ i, ω ⨯₃ r i ≠ 0 := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩ ω hω
    by_contra h0
    push Not at h0
    have h1 := h hω
    rw [star_trivial, dot_inertia] at h1
    simp [h0] at h1
  · intro h
    refine ⟨(inertia_posSemidef (fun i => (hm i).le) r).isHermitian, fun ω hω => ?_⟩
    obtain ⟨i, hi⟩ := h ω hω
    rw [star_trivial, dot_inertia]
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hm j).le (dot_self_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hm i) ?_⟩
    exact lt_of_le_of_ne (dot_self_nonneg _) fun e => hi (dotProduct_self_eq_zero.mp e.symm)

/-- **The parallel axis theorem**: the masses are moved by `d`, and the origin was their centre. -/
theorem parallel_axis (m : ι → ℝ) (r : ι → Vec3) (hc : ∑ i, m i • r i = 0) (d : Vec3) :
    inertia m (fun i => r i + d) =
      inertia m r + (∑ i, m i) • ((d ⬝ᵥ d) • (1 : Mat3) - vecMulVec d d) := by
  refine ext_mulVec fun ω => ?_
  rw [add_mulVec, inertia_mulVec, inertia_mulVec, smul_mulVec, inertia_one, Finset.sum_smul]
  have e : ∀ i, m i • ((r i + d) ⨯₃ (ω ⨯₃ (r i + d))) = m i • (r i ⨯₃ (ω ⨯₃ r i)) +
      m i • (d ⨯₃ (ω ⨯₃ d)) + ((m i • r i) ⨯₃ (ω ⨯₃ d) + d ⨯₃ (ω ⨯₃ (m i • r i))) := fun i => by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add]
    abel
  simp only [e, Finset.sum_add_distrib]
  rw [← map_sum (crossProduct d), ← map_sum (crossProduct ω), hc]
  have h2 : ∑ i, (m i • r i) ⨯₃ (ω ⨯₃ d) = (∑ i, m i • r i) ⨯₃ (ω ⨯₃ d) := by
    rw [map_sum, LinearMap.sum_apply]
  rw [h2, hc]
  simp

/-- **Kinetic energy** of the moving body; `v` is the velocity of the centre of mass. -/
theorem kinetic_energy_eq (m : ι → ℝ) (r : ι → Vec3) (hc : ∑ i, m i • r i = 0) (v ω : Vec3) :
    ∑ i, m i / 2 * ((v + ω ⨯₃ r i) ⬝ᵥ (v + ω ⨯₃ r i)) =
      (∑ i, m i) / 2 * (v ⬝ᵥ v) + ω ⬝ᵥ inertia m r *ᵥ ω / 2 := by
  have h : ∑ i, m i * (v ⬝ᵥ (ω ⨯₃ r i)) = 0 := by
    have : ∀ i, m i * (v ⬝ᵥ (ω ⨯₃ r i)) = v ⬝ᵥ (ω ⨯₃ (m i • r i)) := fun i => by
      rw [map_smul, dotProduct_smul, smul_eq_mul]
    simp only [this]
    rw [← dotProduct_sum, ← map_sum, hc]; simp
  have e : ∀ i, m i / 2 * ((v + ω ⨯₃ r i) ⬝ᵥ (v + ω ⨯₃ r i)) = m i * (v ⬝ᵥ v / 2) +
      m i * ((ω ⨯₃ r i) ⬝ᵥ (ω ⨯₃ r i)) / 2 + m i * (v ⬝ᵥ (ω ⨯₃ r i)) := fun i => by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (ω ⨯₃ r i) v]; ring
  simp only [e, Finset.sum_add_distrib]
  rw [h, dot_inertia, ← Finset.sum_mul, ← Finset.sum_div]
  ring

/-- **Euler's equation from Newton's.** The particle at `r` has the acceleration
`α × r + ω × (ω × r)` relative to the origin (`acceleration_of_point`). -/
theorem euler_from_particles (m : ι → ℝ) (r : ι → Vec3) (ω α : Vec3) :
    ∑ i, r i ⨯₃ (m i • (α ⨯₃ r i + ω ⨯₃ (ω ⨯₃ r i))) =
      inertia m r *ᵥ α + ω ⨯₃ (inertia m r *ᵥ ω) := by
  rw [inertia_mulVec, inertia_mulVec, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext k; fin_cases k <;> simp [cross_apply] <;> ring

variable {f r : ι → Vec3}

/-- **Moving the reference point** by `d` changes the torque by `-d × ∑ f`. -/
theorem torque_shift (f r : ι → Vec3) (d : Vec3) :
    ∑ i, (r i - d) ⨯₃ f i = ∑ i, r i ⨯₃ f i - d ⨯₃ ∑ i, f i := by
  simp only [map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib, map_sum]

/-- Without a net force the torque does not depend on the reference point. -/
theorem torque_of_couple (hf : ∑ i, f i = 0) (d : Vec3) :
    ∑ i, (r i - d) ⨯₃ f i = ∑ i, r i ⨯₃ f i := by
  rw [torque_shift, hf]; simp

/-- **The power of all forces** is that of the total force and the total torque. -/
theorem power_eq (f r : ι → Vec3) (v ω : Vec3) :
    ∑ i, f i ⬝ᵥ (v + ω ⨯₃ r i) = (∑ i, f i) ⬝ᵥ v + (∑ i, r i ⨯₃ f i) ⬝ᵥ ω := by
  rw [sum_dotProduct, sum_dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

end RigidBodyDynamics
