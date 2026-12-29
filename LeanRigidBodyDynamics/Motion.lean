/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanRigidBodyDynamics.Kinematics

/-!
# Rigid motions of space

`Motion` is the group `SE(3)`: a rotation `R` and a position `p`, acting by `x ↦ R x + p`. A motion
is the change from body to world coordinates.

* the group structure, and `act_mul`, `act_inv`: composition acts as composition;
* `act_injective`: a motion is determined by its action;
* `dist_act`: distances are kept.
-/

namespace RigidBodyDynamics

open Matrix ComputationalGeometry.Camera

/-- A rigid motion `x ↦ R x + p`. -/
@[ext] structure Motion where
  /-- the rotation -/
  R : Mat3
  /-- the position of the origin of the body -/
  p : Vec3
  isRot : IsRot R

theorem IsRot.transpose {R : Mat3} (hR : IsRot R) : IsRot Rᵀ :=
  ⟨by simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mem hR.1, by rw [det_transpose, hR.2]⟩

namespace Motion

/-- The action on points. -/
def act (g : Motion) (x : Vec3) : Vec3 := g.R *ᵥ x + g.p

instance : Mul Motion := ⟨fun g h => ⟨g.R * h.R, g.R *ᵥ h.p + g.p, g.isRot.mul h.isRot⟩⟩
instance : One Motion := ⟨⟨1, 0, isRot_one⟩⟩
instance : Inv Motion := ⟨fun g => ⟨g.Rᵀ, -(g.Rᵀ *ᵥ g.p), g.isRot.transpose⟩⟩

@[simp] theorem mul_R (g h : Motion) : (g * h).R = g.R * h.R := rfl
@[simp] theorem mul_p (g h : Motion) : (g * h).p = g.R *ᵥ h.p + g.p := rfl
@[simp] theorem one_R : (1 : Motion).R = 1 := rfl
@[simp] theorem one_p : (1 : Motion).p = 0 := rfl
@[simp] theorem inv_R (g : Motion) : g⁻¹.R = g.Rᵀ := rfl
@[simp] theorem inv_p (g : Motion) : g⁻¹.p = -(g.Rᵀ *ᵥ g.p) := rfl

instance : Group Motion := Group.ofLeftAxioms
  (fun a b c => Motion.ext (by simp [Matrix.mul_assoc]) (by
    simp [mulVec_add, mulVec_mulVec, add_assoc]))
  (fun a => Motion.ext (by simp) (by simp))
  (fun a => Motion.ext (by simp [a.isRot.transpose_mul]) (by simp))

theorem act_mul (g h : Motion) (x : Vec3) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, mulVec_mulVec, add_assoc]

theorem act_one (x : Vec3) : (1 : Motion).act x = x := by simp [act]

/-- From the world back to the body. -/
theorem act_inv (g : Motion) (x : Vec3) : g⁻¹.act (g.act x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_injective {g h : Motion} (e : ∀ x, g.act x = h.act x) : g = h := by
  have hp : g.p = h.p := by simpa [act] using e 0
  refine Motion.ext (ext_mulVec fun v => ?_) hp
  have := e v
  rwa [act, act, hp, add_left_inj] at this

theorem dist_act (g : Motion) (x y : Vec3) :
    (g.act x - g.act y) ⬝ᵥ (g.act x - g.act y) = (x - y) ⬝ᵥ (x - y) := by
  rw [act, act, add_sub_add_right_eq_sub, ← mulVec_sub, g.isRot.dot]

end Motion

end RigidBodyDynamics
