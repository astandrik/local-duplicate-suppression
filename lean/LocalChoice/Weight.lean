module

public import LocalChoice.Balanced

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

def weight (n s : ℕ) (j : Fin t) :=
  (threshold (sides n j) (quota s j))⁻¹

def scale (n s t : ℕ) := √(∑ j : Fin t, (weight n s j)^2)
def margin (n t : ℕ) : ℝ := 1 / (48*t*n^2)

theorem threshold_pos (ts : t ≤ s) (sn : 2*s ≤ n) (j : Fin t) :
    0 < threshold (sides n j) (quota s j) := by
  have h := (slack_hi (qpos ts j) (half sn j)).1
  have b := enough ts sn j
  apply lt_of_lt_of_le _ (cutoff (qpos ts j) (half sn j)).1
  exact div_pos (by linarith) (by positivity)

theorem weight_pos (ts : t ≤ s) (sn : 2*s ≤ n) (j : Fin t) : 0 < weight n s j :=
  inv_pos.mpr (threshold_pos ts sn j)

theorem weight_le (ts : t ≤ s) (sn : 2*s ≤ n) (i j : Fin t) :
    weight n s i ≤ 48 * weight n s j := by
  have pi := threshold_pos ts sn i
  have pj := threshold_pos ts sn j
  have ei := enough ts sn i
  have ej := enough ts sn j
  have size : (sides n i : ℝ) ≤ 3*(sides n j:ℝ) := by
    exact_mod_cast (show sides n i ≤ 3*sides n j by
      have := balance2 n i
      have := balance2 n j
      omega)
  have sl : slack (sides n j) (quota s j) ≤ 4 * slack (sides n i) (quota s i) := by
    have u : (sides n j : ℝ) ≤ sides n i + (3:ℝ) := by
      exact_mod_cast (show sides n j ≤ sides n i + 3 by
        have := balance2 n i
        have := balance2 n j
        omega)
    have v : (quota s i : ℝ) ≤ quota s j + (1:ℝ) := by
      exact_mod_cast (show quota s i ≤ quota s j + 1 by
        have := balance s i
        have := balance s j
        omega)
    have a := (slack_hi (qpos ts i) (half sn i)).1
    unfold slack at *
    linarith
  have a := (slack_hi (qpos ts j) (half sn j)).1
  have c := mul_le_mul sl size (by positivity) (by linarith)
  unfold weight
  field_simp
  apply le_trans (cutoff (qpos ts j) (half sn j)).2.1
  apply le_trans _ (mul_le_mul_of_nonneg_right (cutoff (qpos ts i) (half sn i)).1
    (by norm_num : (0:ℝ) ≤ 48))
  field_simp
  linarith

theorem scale_pos (ht : 0<t) (ts : t ≤ s) (sn : 2*s ≤ n) : 0 < scale n s t := by
  apply Real.sqrt_pos.mpr
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨0,ht⟩,mem_univ _,
    sq_pos_of_pos (weight_pos ts sn _)⟩

theorem scale_le (ts : t ≤ s) (sn : 2*s ≤ n) (j : Fin t) :
    scale n s t ≤ 48*t*weight n s j := by
  have wp := weight_pos ts sn j
  have tp : (1:ℝ) ≤ t := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  calc
    _ ≤ ∑ _ : Fin t, (48 * weight n s j)^2 :=
      sum_le_sum fun i _ ↦ pow_le_pow_left₀ (weight_pos ts sn i).le (weight_le ts sn i j) _
    _ = t * (48 * weight n s j)^2 := by simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (show (t:ℝ) ≤ (t:ℝ)^2 by nlinarith) (sq_nonneg (48 * weight n s j))
      linarith

theorem margin_le (ts : t ≤ s) (sn : 2*s ≤ n) (j : Fin t) :
    margin n t ≤ (scale n s t)⁻¹ * (weight n s j * (1 / (sides n j : ℝ)^2)) := by
  have ht := Nat.zero_lt_of_lt j.isLt
  have np : 0 < n := by omega
  have sp := scale_pos ht ts sn
  have wp := weight_pos ts sn j
  have np' := enough ts sn j
  have sq : (sides n j : ℝ)^2 ≤ (n:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast sides_cap (n := n) j) _
  have bd := mul_le_mul (scale_le ts sn j) sq (sq_nonneg _) (by positivity)
  unfold margin
  field_simp
  linarith

end Regular
end LocalChoice
