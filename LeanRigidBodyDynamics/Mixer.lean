/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Four motors with limits

Every motor gives between `0` and `top`. `mix T a b c` is what each must give for the thrust `T` and the
torques of roll, pitch and yaw; `a`, `b`, `c` are these torques per motor.

* `unmix_mix`, `mix_unmix`: thrust and torques determine the motors and conversely.
* `exists_thrust_iff`: **torques can be had, with some thrust, exactly if the parts of the motors differ
  by at most `top`**; `exists_thrust_iff_roll_pitch`: without yaw, if `2 (|a| + |b|) ≤ top`.
* `clip_counterexample`: cutting motors off at `0` halves roll and pitch nearly, turns the vehicle about
  its yaw axis and raises the thrust, though another thrust would give all three torques.
* `priority`, the rule "yaw gives way first, then the thrust": `priority_le_top_iff`: it keeps to the
  upper limit exactly if the largest part does; `priority_nonneg_iff`, `priority_negative`: **it does
  not keep to the lower one**; `priority_eq_iff`, `yawScale_eq_one_iff`: when it gives what was asked.
* `raised_feasible`: a thrust that is raised where necessary keeps to both limits.
* `feasible_mono`, `battery_counterexample`: a lower voltage makes the possible set smaller.
* `offset_feasible_iff`: with the centre of mass off the middle by `δ` hovering takes a torque, and needs
  `|δ| ≤ 1/4` and `T/4 + T |δ| ≤ top`.
-/

namespace RigidBodyDynamics

/-- What the motors front right, rear right, rear left, front left must give. -/
def mix {𝕜 : Type*} [Field 𝕜] (T a b c : 𝕜) : Fin 4 → 𝕜 :=
  ![T / 4 - a + b + c, T / 4 - a - b - c, T / 4 + a - b + c, T / 4 + a + b - c]

/-- Thrust and torques of the motors `m`. -/
def unmix {𝕜 : Type*} [Field 𝕜] (m : Fin 4 → 𝕜) : 𝕜 × 𝕜 × 𝕜 × 𝕜 :=
  (m 0 + m 1 + m 2 + m 3, (-m 0 - m 1 + m 2 + m 3) / 4, (m 0 - m 1 - m 2 + m 3) / 4,
    (m 0 - m 1 + m 2 - m 3) / 4)

theorem unmix_mix (T a b c : ℝ) : unmix (mix T a b c) = (T, a, b, c) := by
  simp only [unmix, mix, Matrix.cons_val]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring

theorem mix_unmix (m : Fin 4 → ℝ) :
    mix (unmix m).1 (unmix m).2.1 (unmix m).2.2.1 (unmix m).2.2.2 = m := by
  ext i; fin_cases i <;> simp [mix, unmix] <;> ring

/-- Within the limits of the motors. -/
def Feasible (top : ℝ) (m : Fin 4 → ℝ) : Prop := ∀ i, 0 ≤ m i ∧ m i ≤ top

theorem mix_apply (T a b c : ℝ) (i : Fin 4) : mix T a b c i = T / 4 + mix 0 a b c i := by
  fin_cases i <;> simp [mix] <;> ring

/-- **Which torques can be had**, with whatever thrust. -/
theorem exists_thrust_iff {top a b c : ℝ} :
    (∃ T, Feasible top (mix T a b c)) ↔ ∀ i j, mix 0 a b c i - mix 0 a b c j ≤ top := by
  constructor
  · rintro ⟨T, h⟩ i j
    have h1 := (h i).2
    have h2 := (h j).1
    rw [mix_apply] at h1 h2
    linarith
  · intro h
    obtain ⟨j, hj⟩ := Finite.exists_min (mix 0 a b c)
    refine ⟨-4 * mix 0 a b c j, fun i => ?_⟩
    rw [mix_apply]
    constructor
    · linarith [hj i]
    · linarith [h i j]

theorem exists_thrust_iff_roll_pitch {top a b : ℝ} :
    (∃ T, Feasible top (mix T a b 0)) ↔ 2 * (|a| + |b|) ≤ top := by
  rw [exists_thrust_iff]
  constructor
  · intro h
    have h01 := h 0 2; have h10 := h 2 0; have h13 := h 1 3; have h31 := h 3 1
    simp [mix] at h01 h10 h13 h31
    rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases b with ⟨e', _⟩ | ⟨e', _⟩ <;>
      rw [e, e'] <;> linarith
  · intro h i j
    have h1 := abs_le.mp (le_refl |a|)
    have h2 := abs_le.mp (le_refl |b|)
    fin_cases i <;> fin_cases j <;> simp [mix] <;> linarith

/-- **Cut off at the limits.** `top = 1`; asked are the thrust `2/5` and `a = b = 1/5`, no yaw. One motor
would have to pull down. After cutting it off: thrust `7/10`, `a = b = 1/8`, and the yaw `-3/40`.
With the thrust `2` all the torques were possible. -/
theorem clip_counterexample :
    unmix (fun i => max 0 (min (mix (2 / 5) (1 / 5) (1 / 5) 0 i) 1)) =
        ((7 / 10, 1 / 8, 1 / 8, -3 / 40) : ℚ × ℚ × ℚ × ℚ) ∧
      ∀ i, 0 ≤ mix (2 : ℚ) (1 / 5) (1 / 5) 0 i ∧ mix (2 : ℚ) (1 / 5) (1 / 5) 0 i ≤ 1 := by
  constructor
  · norm_num [unmix, mix]
  · intro i; fin_cases i <;> norm_num [mix]

/-! ## The mixer with priorities -/

/-- The common part of the motors: a quarter of the thrust, less if the largest part `hi` leaves less
room, never negative. -/
noncomputable def common (top T hi : ℝ) : ℝ := max (min (T / 4) (top - hi)) 0

/-- The motors, for the parts `q` with the maximum `hi`. -/
noncomputable def priority (top T hi : ℝ) (q : Fin 4 → ℝ) (i : Fin 4) : ℝ := common top T hi + q i

variable {top T hi : ℝ} {q : Fin 4 → ℝ}

/-- **The upper limit** is kept exactly if the largest part alone is within it. -/
theorem priority_le_top_iff (h : IsGreatest (Set.range q) hi) :
    (∀ i, priority top T hi q i ≤ top) ↔ hi ≤ top := by
  obtain ⟨⟨j, hj⟩, hm⟩ := h
  constructor
  · intro h
    have h1 := h j
    rw [priority, hj] at h1
    have h2 : 0 ≤ common top T hi := le_max_right _ _
    linarith
  · intro h i
    have h1 : common top T hi ≤ top - hi := max_le (min_le_right _ _) (by linarith)
    have h2 : q i ≤ hi := hm ⟨i, rfl⟩
    rw [priority]; linarith

/-- **The lower limit** is kept exactly if the common part makes up for the smallest one. -/
theorem priority_nonneg_iff :
    (∀ i, 0 ≤ priority top T hi q i) ↔ ∀ i, -q i ≤ common top T hi := by
  simp only [priority]
  exact forall_congr' fun i => by constructor <;> intro h <;> linarith

/-- **It is not always**: asked for as above, one motor gets `-3/10`. -/
theorem priority_negative : IsGreatest (Set.range (mix 0 (1 / 5) (1 / 5) (0 : ℝ))) (2 / 5) ∧
    priority 1 (2 / 5) (2 / 5) (mix 0 (1 / 5) (1 / 5) 0) 1 = -3 / 10 := by
  refine ⟨⟨⟨3, by norm_num [mix]⟩, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [mix]
  · norm_num [priority, common, mix]

/-- **When it gives the thrust that was asked for.** -/
theorem priority_eq_iff (hT : 0 ≤ T) :
    (∀ i, priority top T hi q i = T / 4 + q i) ↔ T = 0 ∨ T / 4 + hi ≤ top := by
  have e : (∀ i, priority top T hi q i = T / 4 + q i) ↔ common top T hi = T / 4 := by
    simp only [priority]
    exact ⟨fun h => by linarith [h 0], fun h i => by rw [h]⟩
  rw [e, common]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h0 : 0 < T := lt_of_le_of_ne hT (Ne.symm hc.1)
    have h1 : max (min (T / 4) (top - hi)) 0 < T / 4 :=
      max_lt ((min_le_right _ _).trans_lt (by linarith)) (by linarith)
    exact h1.ne h
  · rintro (rfl | h)
    · rw [zero_div]; exact max_eq_right (min_le_left _ _)
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]

/-- **Before the motors' limits the torques are those of the parts**, and the thrust is four times
the common part. -/
theorem priority_unmix (top T hi a b c : ℝ) :
    unmix (priority top T hi (mix 0 a b c)) = (4 * common top T hi, a, b, c) := by
  have e : priority top T hi (mix 0 a b c) = mix (4 * common top T hi) a b c := by
    ext i; rw [mix_apply, priority]; ring
  rw [e, unmix_mix]

/-- How much of the yaw is kept: as much as every motor has room for, `keep` at least. -/
noncomputable def yawScale (keep top T : ℝ) (rp y : Fin 4 → ℝ) : ℝ :=
  max (min 1 (Finset.univ.inf' Finset.univ_nonempty fun i =>
    if 0 < y i then max (top - T / 4 - rp i) 0 / y i else 1)) keep

/-- **When the yaw is kept whole.** -/
theorem yawScale_eq_one_iff {keep : ℝ} (hk : keep < 1) (rp y : Fin 4 → ℝ) :
    yawScale keep top T rp y = 1 ↔ ∀ i, 0 < y i → T / 4 + rp i + y i ≤ top := by
  have h1 : yawScale keep top T rp y = 1 ↔ 1 ≤ Finset.univ.inf' Finset.univ_nonempty fun i =>
      if 0 < y i then max (top - T / 4 - rp i) 0 / y i else 1 := by
    rw [yawScale]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      exact (max_lt ((min_le_right _ _).trans_lt hc) hk).ne h
    · intro h
      rw [min_eq_left h, max_eq_left hk.le]
  rw [h1, Finset.le_inf'_iff]
  refine ⟨fun h i hi => ?_, fun h i _ => ?_⟩
  · have := h i (Finset.mem_univ i)
    rw [ite_eq_left hi, le_div_iff₀ hi, one_mul, le_max_iff] at this
    rcases this with h | h <;> linarith
  · by_cases hi : 0 < y i
    · rw [ite_eq_left hi, le_div_iff₀ hi, one_mul]
      exact le_max_of_le_left (by linarith [h i hi])
    · rw [ite_eq_right hi]

/-- **A thrust that is raised where necessary**: with the common part at least `-lo` and at most
`top - hi` both limits are kept, as soon as the parts differ by no more than `top`. The thrust is
then larger than asked: that is the price. -/
theorem raised_feasible {lo : ℝ} (h1 : ∀ i, lo ≤ q i) (h2 : ∀ i, q i ≤ hi) (h : hi - lo ≤ top) :
    Feasible top fun i => max (min (T / 4) (top - hi)) (-lo) + q i := fun i =>
  ⟨by linarith [h1 i, le_max_right (min (T / 4) (top - hi)) (-lo)],
    by linarith [h2 i, max_le (min_le_right (T / 4) (top - hi)) (show -lo ≤ top - hi by linarith)]⟩

/-! ## Battery and centre of mass -/

theorem feasible_mono {top' : ℝ} (h : top ≤ top') {m : Fin 4 → ℝ} (hm : Feasible top m) :
    Feasible top' m := fun i => ⟨(hm i).1, (hm i).2.trans h⟩

/-- What a full battery allows a lower one does not. -/
theorem battery_counterexample : Feasible 1 (mix 2 (1 / 5) (1 / 5) 0) ∧
    ¬ Feasible (4 / 5) (mix 2 (1 / 5) (1 / 5) 0) := by
  constructor
  · intro i; fin_cases i <;> norm_num [mix]
  · intro h
    have := (h 3).2
    norm_num [mix] at this

/-- **The centre of mass off the middle**: hovering takes the torque `T δ` (`δ`: the offset over four
times the arm). -/
theorem offset_feasible_iff {δ : ℝ} (hT : 0 < T) :
    Feasible top (mix T (T * δ) 0 0) ↔ |δ| ≤ 1 / 4 ∧ T / 4 + T * |δ| ≤ top := by
  have e : T * |δ| = |T * δ| := by rw [abs_mul, abs_of_pos hT]
  have e' : |δ| ≤ 1 / 4 ↔ |T * δ| ≤ T / 4 := by
    rw [← e]; constructor <;> intro h <;> nlinarith
  rw [e', e]
  constructor
  · intro h
    have h0 := h 0; have h2 := h 2
    simp [mix] at h0 h2
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rcases abs_cases (T * δ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  · rintro ⟨h1, h2⟩ i
    have h3 := abs_le.mp h1
    have h4 := le_abs_self (T * δ)
    have h5 := neg_abs_le (T * δ)
    fin_cases i <;> simp [mix] <;> constructor <;> linarith

end RigidBodyDynamics
