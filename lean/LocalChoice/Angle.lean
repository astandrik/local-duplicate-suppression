module

public import LocalChoice.Dimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

/-- Evaluate an angle in units of half the regular polygon spacing. -/
def phase (N : ℕ) (u : ℝ) := u * (π / N)

def A (N l : ℕ) := cos (phase N (l-1))
def Z (N l : ℕ) := cos (phase N (l+1))
def threshold (N l : ℕ) := (A N l + max 0 (Z N l))/2

def original (N i : ℕ) := phase N (2*i)
def center (N l a : ℕ) := phase N (2*a+l-1)
def proj (N l a i : ℕ) := cos (original N i - center N l a)

theorem phase0 (N) : phase N 0 = 0 := by simp [phase]

theorem phaseN (hn : 0 < N) : phase N N = π := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  unfold phase
  field_simp

theorem phase_le {x y : ℝ} (h : x ≤ y) : phase N x ≤ phase N y :=
  mul_le_mul_of_nonneg_right h (by positivity)

theorem phase_pos {x : ℝ} (h : 0 ≤ x) : 0 ≤ phase N x :=
  mul_nonneg h (by positivity)

theorem turn (hn : 0 < N) (y : ℝ) : phase N (2*N-y) = 2*π-phase N y := by
  unfold phase
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  field_simp

theorem arc_inside (pos : 0 < l) (half : 2*l ≤ N)
    (ia : a ≤ i) (il : i < a+l) : A N l ≤ proj N l a i := by
  have n : 0 < N := by omega
  have tight : |2*(i:ℝ)-(2*a+l-1)| ≤ (l:ℝ)-1 := by
    have h₁ : (a:ℝ) ≤ i := by exact_mod_cast ia
    have h₂ : (i:ℝ)+1 ≤ (a:ℝ)+l := by exact_mod_cast Nat.succ_le_of_lt il
    rw [abs_le]
    constructor <;> linarith
  let x := 2*(i:ℝ)-(2*a+l-1)
  have eq : phase N |x| = |original N i - center N l a| := by
    unfold original center phase x
    rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ π/(N:ℝ))]
  unfold A proj
  rw [← cos_abs (original N i - center N l a),← eq]
  have le : (l:ℝ) ≤ N := by exact_mod_cast (by omega : l ≤ N)
  exact cos_le_cos_of_nonneg_of_le_pi (phase_pos (abs_nonneg _))
    ((phase_le (by linarith : (l:ℝ)-1 ≤ N)).trans_eq (phaseN n)) (phase_le tight)

theorem arc_outside (pos : 0 < l) (room : a+l ≤ N) (hi : i < N)
    (miss : ¬(a ≤ i ∧ i < a+l)) : proj N l a i ≤ Z N l := by
  let x := 2*(i:ℝ)-(2*a+l-1)
  have dist : (l:ℝ)+1 ≤ |x| ∧ |x| ≤ 2*N-((l:ℝ)+1) := by
    have h₁ : (a:ℝ)+l ≤ N := by exact_mod_cast room
    have h₂ : (i:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi
    have ha : 0 ≤ (a:ℝ) := by positivity
    have hy : 0 ≤ (i:ℝ) := by positivity
    constructor
    · unfold x
      by_cases lo : i < a
      · have h : (i:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt lo
        exact le_trans (by linarith) (neg_le_abs _)
      have h : (a:ℝ)+l ≤ i := by exact_mod_cast (by omega : a+l ≤ i)
      exact le_trans (by linarith) (le_abs_self _)
    · unfold x
      rw [abs_le]
      constructor <;> linarith
  have eq : phase N |x| = |original N i - center N l a| := by
    unfold original center phase x
    rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ π/(N:ℝ))]
  have n : 0 < N := by omega
  unfold Z proj
  rw [← cos_abs (original N i - center N l a),← eq]
  by_cases le : |x| ≤ (N:ℝ)
  · exact cos_le_cos_of_nonneg_of_le_pi (phase_pos (by positivity))
      ((phase_le le).trans_eq (phaseN n)) (phase_le dist.1)
  rw [← cos_two_pi_sub,← turn n]
  exact cos_le_cos_of_nonneg_of_le_pi (phase_pos (by positivity))
    ((phase_le (by linarith : 2*(N:ℝ)-|x| ≤ N)).trans_eq (phaseN n))
    (phase_le (by linarith [dist.2]))

end Regular
end LocalChoice
