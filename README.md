# LeanRigidBodyDynamics

The mechanics of a rigid body in Lean 4 and Mathlib: kinematics, the
Newton–Euler equations, and what happens when they are computed in time steps.

All results are known mathematics. Rotations and quaternions come from
[LeanComputationalGeometry](https://github.com/yuiseki/LeanComputationalGeometry).

## Conventions

`R` takes body coordinates to world coordinates. The angular velocity `ω`, the
force `f`, the torque `τ` and the inertia tensor `J` are given in the body, the
position `p` and the velocity `v` of the centre of mass in the world:

```
p' = v      m v' = m g + R f      R' = R [ω]×      J ω' = τ - ω × J ω
```

## Kinematics

| Result | Name |
|---|---|
| Every differentiable motion in SO(3) has exactly one angular velocity | `exists_unique_bodyRate` |
| Derivative of a vector given in the turning body | `hasDerivAt_rotate` |
| Velocity and acceleration of a point of the body | `velocity_of_point`, `acceleration_of_point` |
| The same for a point that moves in the body, with the Coriolis term | `acceleration_of_moving_point` |
| Another world frame, another body frame | `bodyRate_world_change`, `bodyRate_body_change` |
| `q' = ½ q ω` for the quaternion is `R' = R [ω]×` for the matrix | `hasDerivAt_quatRot` |
| SE(3) as a group acting on space | `Motion`, `act_mul`, `dist_act` |

## Dynamics

| Result | Name |
|---|---|
| The inertia tensor is positive semidefinite | `inertia_posSemidef` |
| It is positive definite iff the masses are not on one line through the origin | `inertia_posDef_iff` |
| The parallel axis theorem for the whole tensor | `parallel_axis` |
| Kinetic energy = that of the centre of mass + that of the rotation | `kinetic_energy_eq` |
| Euler's equation follows from Newton's law for the particles | `euler_from_particles` |
| Forces at several points as one force and one torque; their power | `torque_shift`, `power_eq` |
| Momentum and angular momentum change by force and torque | `momentum`, `angularMomentum` |
| The energy changes by the power | `kinetic_deriv`, `energy` |
| What is conserved | `momentum_const`, `angularMomentum_const`, `energy_const` |

## Discrete time

| Result | Name |
|---|---|
| Euler's step for the matrix leaves SO(3), by `-h² [ω]×²` | `euler_not_rotation` |
| Euler's step makes the quaternion longer | `normSq_eulerStep` |
| Normalised, it is an exact turn about the right axis by `2 arctan (h ω / 2)` | `normStep_eq_turn` |
| That angle is too small by at most `(h ω)³ / 12` | `angle_error_le` |
| The exact turn for constant angular velocity | `hasDerivAt_turn` |
| Steps by unit quaternions stay in SO(3) | `iterate_isRot` |
| Semi-implicit and explicit Euler under constant acceleration, after `n` steps: off by `± T h a / 2` | `semiImplicit_eq`, `explicit_eq` |
| Euler's step for a free body never lowers the energy or the length of the angular momentum | `free_step_energy_ge`, `free_step_angularMomentum` |
| From the local to the global error of a one-step method | `global_error_le` |
| Euler's method converges with first order | `euler_converges` |

## Motors with limits

| Result | Name |
|---|---|
| Torques are possible with some thrust iff the motors' parts differ by at most the limit | `exists_thrust_iff`, `exists_thrust_iff_roll_pitch` |
| Cutting motors off gives other torques than asked | `clip_counterexample` |
| A mixer where yaw and thrust give way: when it keeps to the limits, when it gives what was asked | `priority_le_top_iff`, `priority_nonneg_iff`, `priority_eq_iff`, `yawScale_eq_one_iff` |
| Raising the thrust keeps to both limits | `raised_feasible` |
| It does so with the smallest change of the thrust, and by how much | `raised_optimal`, `raised_error_eq` |
| The largest share of all torques, or of the yaw alone with roll and pitch kept whole | `scale_optimal`, `yawShare_isGreatest` |
| How far off every way of driving the motors must be, and one that comes that close | `error_ge`, `clip_error_le` |
| Lower voltage, centre of mass off the middle | `battery_counterexample`, `offset_feasible_iff` |

`audit/probe_mixer.py` runs the mixer of a real vehicle on such inputs; see `docs/IMPLEMENTATION_AUDIT.md` of LeanStateEstimation.

## What is not claimed

- The body is a finite set of point masses. Continuous mass distributions are
  not treated.
- That the Newton–Euler equations have solutions is not proved. The theorems
  are about every solution.
- `euler_converges` needs a Lipschitz constant on a set that contains the exact
  and the computed values. It is not worked out for the full Newton–Euler system.
- Rounding errors are not treated.

## Build

```
lake exe cache get
lake build
scripts/audit.sh
```

`lake build` also checks that no theorem uses axioms beyond the usual three of
Lean; the script looks for unfinished proofs in the source.
