module

public import LocalChoice.Angle

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

def slack (N l : ℕ) : ℝ := N - 2*l + 2

theorem slack_hi (pos : 0 < l) (half : 2*l ≤ N) :
    2 ≤ slack N l ∧ slack N l ≤ (N:ℝ) := by
  unfold slack
  have r : 1 ≤ (l:ℝ) := by exact_mod_cast pos
  have h : 2*(l:ℝ) ≤ N := by exact_mod_cast half
  constructor <;> linarith

theorem phase_half (half : 2*l ≤ N) (n : 0 < N) : phase N l ≤ π/2 := by
  have h : (l:ℝ) ≤ (N:ℝ)/2 := by
    have h' : 2*(l:ℝ) ≤ N := by exact_mod_cast half
    linarith
  apply (phase_le h).trans
  have e := phaseN n
  unfold phase at *
  linarith

theorem height (pos : 0 < l) (half : 2*l ≤ N) :
    slack N l / N ≤ A N l ∧ A N l ≤ 2 * slack N l / N := by
  have n : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have one : 1 ≤ (l:ℝ) := by exact_mod_cast pos
  have lo := phase_pos (N := N) (by linarith : 0 ≤ (l:ℝ)-1)
  have hi := (phase_le (sub_le_self (l:ℝ) zero_le_one)).trans
    (phase_half half (by omega))
  unfold A
  constructor
  · apply le_trans _ (one_sub_mul_le_cos lo hi)
    unfold phase slack
    have := pi_pos
    field_simp
    linarith
  · rw [← Real.sin_pi_div_two_sub]
    apply (Real.sin_le (sub_nonneg.mpr hi)).trans
    have sl := (slack_hi pos half).1
    have e : π/2-phase N (l-1) = π * slack N l / (2*N) := by
      unfold phase slack
      field_simp
      ring
    rw [e]
    field_simp
    linarith [pi_le_four]

theorem sin_size (pos : 0 < l) (half : 2*l ≤ N) :
    2/(N:ℝ) ≤ sin (phase N l) := by
  have n : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply le_trans _ (mul_le_sin (phase_pos (by positivity)) (phase_half half (by omega)))
  have one : 1 ≤ (l:ℝ) := by exact_mod_cast pos
  have := Real.pi_pos
  unfold phase
  field_simp
  linarith

theorem gap (pos : 0 < l) (half : 2*l ≤ N) :
    8/(N:ℝ)^2 ≤ A N l - Z N l := by
  have e : A N l - Z N l = 2 * (sin (phase N l) * sin (phase N 1)) := by
    unfold A Z
    rw [cos_sub_cos]
    have p : (phase N (l-1)+phase N (l+1))/2 = phase N l := by unfold phase;ring
    have u : (phase N (l-1)-phase N (l+1))/2 = -phase N 1 := by unfold phase;ring
    rw [p,u,sin_neg]
    ring
  have f : 2/(N:ℝ) ≤ sin (phase N 1) := by
    simpa using sin_size (l := 1) (by omega) (by omega : 2*1 ≤ N)
  rw [e]
  have lo := sin_size pos half
  have b : 0 ≤ 2/(N:ℝ) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul lo f b (b.trans lo))
    (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_eq
  ring

theorem cutoff (pos : 0 < l) (half : 2*l ≤ N) :
    slack N l/(2*N) ≤ threshold N l ∧ threshold N l ≤ 2*slack N l/N ∧
    threshold N l + 1/(N:ℝ)^2 ≤ A N l ∧ Z N l ≤ threshold N l - 1/(N:ℝ)^2 := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have np : (0:ℝ) < N := by linarith
  obtain ⟨lo,hi⟩ := height pos half
  have diff : 2/(N:ℝ)^2 ≤ A N l - max 0 (Z N l) := by
    rcases le_total 0 (Z N l) with ge|le
    · rw [max_eq_right ge]
      exact (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)).trans (gap pos half)
    rw [max_eq_left le,sub_zero]
    apply le_trans _ lo
    have sl := (slack_hi pos half).1
    field_simp
    nlinarith
  have mz : 0 ≤ max 0 (Z N l) := le_max_left _ _
  have mz' : Z N l ≤ max 0 (Z N l) := le_max_right _ _
  have pos' : 0 ≤ 1/(N:ℝ)^2 := by positivity
  have e : slack N l/(2*N) = (slack N l/N)/2 := by ring
  rw [e]
  unfold threshold
  rw [show 2/(N:ℝ)^2 = 2*(1/(N:ℝ)^2) by ring] at diff
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end Regular
end LocalChoice
