/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanRigidBodyDynamics.Mixer

/-!
# What to give when not everything can be given

The motors get a common part `t` and their parts `q i` of the torques, `lo ≤ q i ≤ hi`, and each has to stay
in `[0, top]`.

* `common_feasible_iff`: with the torques kept whole, `t` may be anything in `[-lo, top - hi]`.
* `raised_optimal`, `raised_error_eq`: **`raised_feasible` changes the thrust by as little as possible**,
  and by how much.
* `scale_feasible_iff`, `scale_optimal`: if the parts differ by more than `top`, all torques together can be
  given up to the share `top / (hi - lo)`.
* `yawShare`, `yawShare_isGreatest`: **with roll and pitch kept whole, the largest share of the yaw
  that is possible with some thrust.**
* `error_ge`, `clip_error_le`: **no motors within the limits come closer than `(hi - lo - top) / 2`** to
  the parts, and cutting off around the middle comes that close.
-/

namespace RigidBodyDynamics

variable {top hi lo : ℝ} {q : Fin 4 → ℝ}

/-- **Which common parts are possible.** -/
theorem common_feasible_iff (h1 : IsLeast (Set.range q) lo) (h2 : IsGreatest (Set.range q) hi)
    (t : ℝ) : Feasible top (fun i => t + q i) ↔ -lo ≤ t ∧ t ≤ top - hi := by
  obtain ⟨⟨i, hi'⟩, l⟩ := h1
  obtain ⟨⟨j, hj⟩, g⟩ := h2
  constructor
  · intro h
    have := (h i).1; have := (h j).2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ i
    have := l ⟨i, rfl⟩; have := g ⟨i, rfl⟩
    constructor <;> linarith

/-- **The smallest change of the thrust**: any other possible common part is at least as far from what was
asked. -/
theorem raised_optimal (h1 : IsLeast (Set.range q) lo) (h2 : IsGreatest (Set.range q) hi) (T : ℝ)
    {t : ℝ} (ht : Feasible top fun i => t + q i) :
    |max (min (T / 4) (top - hi)) (-lo) - T / 4| ≤ |t - T / 4| := by
  obtain ⟨h3, h4⟩ := (common_feasible_iff h1 h2 t).mp ht
  rcases le_total (T / 4) (top - hi) with h | h
  · rw [min_eq_left h]
    rcases le_total (T / 4) (-lo) with h' | h'
    · rw [max_eq_right h', abs_of_nonneg (by linarith)]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [max_eq_left h', sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_right h, max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    exact le_trans (by linarith) (neg_le_abs _)

/-- And how large it is, for the thrust: four times what is missing below or above. -/
theorem raised_error_eq (h : hi - lo ≤ top) (T : ℝ) :
    4 * max (min (T / 4) (top - hi)) (-lo) - T =
      max 0 (-4 * lo - T) - max 0 (T - 4 * (top - hi)) := by
  rcases le_total (T / 4) (top - hi) with h1 | h1
  · rw [min_eq_left h1, max_eq_left (a := (0 : ℝ)) (b := T - 4 * (top - hi)) (by linarith)]
    rcases le_total (T / 4) (-lo) with h' | h'
    · rw [max_eq_right h', max_eq_right (by linarith)]; ring
    · rw [max_eq_left h', max_eq_left (by linarith)]; ring
  · rw [min_eq_right h1, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring

/-! ## A share of the torques -/

/-- A share `s` of all torques is possible with some thrust exactly if `s` times the span is within `top`. -/
theorem scale_feasible_iff (h1 : IsLeast (Set.range q) lo) (h2 : IsGreatest (Set.range q) hi) {s : ℝ}
    (hs : 0 ≤ s) : (∃ t, Feasible top fun i => t + s * q i) ↔ s * (hi - lo) ≤ top := by
  obtain ⟨⟨i, hi'⟩, l⟩ := h1
  obtain ⟨⟨j, hj⟩, g⟩ := h2
  constructor
  · rintro ⟨t, h⟩
    have a := (h i).1; have b := (h j).2
    simp only [hi', hj] at a b
    linarith
  · intro h
    refine ⟨-(s * lo), fun i => ?_⟩
    have a := mul_le_mul_of_nonneg_left (l ⟨i, rfl⟩) hs
    have b := mul_le_mul_of_nonneg_left (g ⟨i, rfl⟩) hs
    constructor <;> linarith

/-- **The largest share.** -/
theorem scale_optimal (h1 : IsLeast (Set.range q) lo) (h2 : IsGreatest (Set.range q) hi)
    (h0 : 0 ≤ top) (h : top < hi - lo) :
    IsGreatest {s | 0 ≤ s ∧ ∃ t, Feasible top fun i => t + s * q i} (top / (hi - lo)) := by
  have hd : 0 < hi - lo := by linarith
  have hs : 0 ≤ top / (hi - lo) := div_nonneg h0 hd.le
  refine ⟨⟨hs, (scale_feasible_iff h1 h2 hs).mpr (by rw [div_mul_cancel₀ _ hd.ne'])⟩, ?_⟩
  rintro s ⟨hs', h'⟩
  rw [le_div_iff₀ hd]
  exact (scale_feasible_iff h1 h2 hs').mp h'

/-- Any parts are possible with some thrust exactly if no two differ by more than `top`. -/
theorem exists_common_iff (q : Fin 4 → ℝ) :
    (∃ t, Feasible top fun i => t + q i) ↔ ∀ i j, q i - q j ≤ top := by
  constructor
  · rintro ⟨t, h⟩ i j
    have := (h i).2; have := (h j).1
    linarith
  · intro h
    obtain ⟨j, hj⟩ := Finite.exists_min q
    exact ⟨-q j, fun i => ⟨by linarith [hj i], by linarith [h i j]⟩⟩

open Classical in
/-- How much of the yaw parts `y` fits next to the parts `rp` of roll and pitch: for every two motors, the
room between them over what the yaw takes of it. -/
noncomputable def yawShare (top : ℝ) (rp y : Fin 4 → ℝ) : ℝ :=
  min 1 (Finset.univ.inf' Finset.univ_nonempty fun p : Fin 4 × Fin 4 =>
    if 0 < y p.1 - y p.2 then (top - (rp p.1 - rp p.2)) / (y p.1 - y p.2) else 1)

/-- **Roll and pitch first**: if they are possible with some thrust, `yawShare` is the largest share of the
yaw that is possible together with them. -/
theorem yawShare_isGreatest {rp : Fin 4 → ℝ} (y : Fin 4 → ℝ) (h : ∀ i j, rp i - rp j ≤ top) :
    IsGreatest {s | 0 ≤ s ∧ s ≤ 1 ∧ ∃ t, Feasible top fun i => t + (rp i + s * y i)}
      (yawShare top rp y) := by
  have key : ∀ s, 0 ≤ s → s ≤ 1 →
      ((∃ t, Feasible top fun i => t + (rp i + s * y i)) ↔ s ≤ yawShare top rp y) := by
    intro s h0 h1
    rw [exists_common_iff (fun i => rp i + s * y i), yawShare, le_min_iff, Finset.le_inf'_iff]
    constructor
    · refine fun H => ⟨h1, fun p _ => ?_⟩
      split_ifs with hp
      · rw [le_div_iff₀ hp]; linarith [H p.1 p.2]
      · exact h1
    · rintro ⟨-, H⟩ i j
      have := H (i, j) (Finset.mem_univ _)
      by_cases hp : 0 < y i - y j
      · rw [ite_eq_left hp, le_div_iff₀ hp] at this; linarith
      · have h2 := mul_nonneg h0 (sub_nonneg.mpr (sub_nonpos.mp (not_lt.mp hp)))
        linarith [h i j]
  have hs0 : 0 ≤ yawShare top rp y := by
    refine (key 0 le_rfl zero_le_one).mp ?_
    simpa using (exists_common_iff rp).mpr h
  have hs1 : yawShare top rp y ≤ 1 := min_le_left _ _
  exact ⟨⟨hs0, hs1, (key _ hs0 hs1).mpr le_rfl⟩, fun s ⟨a, b, c⟩ => (key s a b).mp c⟩

/-! ## How far off it must be -/

/-- **A lower bound for every way of driving the motors.** -/
theorem error_ge (h1 : IsLeast (Set.range q) lo) (h2 : IsGreatest (Set.range q) hi) {m : Fin 4 → ℝ}
    (hm : Feasible top m) (t : ℝ) : ∃ i, (hi - lo - top) / 2 ≤ |m i - (t + q i)| := by
  obtain ⟨⟨i, hi'⟩, -⟩ := h1
  obtain ⟨⟨j, hj⟩, -⟩ := h2
  by_contra h
  push Not at h
  have a := (abs_lt.mp (h i)).2; have b := (abs_lt.mp (h j)).1
  have := (hm i).1; have := (hm j).2
  rw [hi'] at a; rw [hj] at b
  linarith

/-- **It is reached** by cutting off, if the common part is in the middle: `(top - hi - lo) / 2`. -/
theorem clip_error_le (h1 : ∀ i, lo ≤ q i) (h2 : ∀ i, q i ≤ hi) (h0 : 0 ≤ top)
    (h : top ≤ hi - lo) :
    (Feasible top fun i => max 0 (min ((top - hi - lo) / 2 + q i) top)) ∧
      ∀ i, |max 0 (min ((top - hi - lo) / 2 + q i) top) - ((top - hi - lo) / 2 + q i)| ≤
        (hi - lo - top) / 2 := by
  refine ⟨fun i => ⟨le_max_left _ _, max_le h0 (min_le_right _ _)⟩, fun i => ?_⟩
  have a := h1 i; have b := h2 i
  rcases le_total ((top - hi - lo) / 2 + q i) top with h' | h'
  · rw [min_eq_left h']
    rcases le_total 0 ((top - hi - lo) / 2 + q i) with h'' | h''
    · rw [max_eq_right h'', sub_self, abs_zero]; linarith
    · rw [max_eq_left h'', zero_sub, abs_neg, abs_of_nonpos h'']; linarith
  · rw [min_eq_right h', max_eq_right h0, abs_of_nonpos (by linarith)]; linarith

end RigidBodyDynamics
