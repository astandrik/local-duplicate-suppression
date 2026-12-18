module
public import LocalChoice.Project
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace LocalChoice.Geometry

variable {n r : ℕ}

def rootBinom (r : ℕ) (j : ℕ) : ℝ := Real.sqrt ((2*r).choose j : ℝ)
def raw (r : ℕ) (t : ℝ) : Vec (2*r+1) := fun j ↦ rootBinom r j * t^j.val
def height (r : ℕ) (t : ℝ) := (t^2+1)^r
def liftPoint (r : ℕ) (t : ℝ) : Vec (2*r+1) := (height r t)⁻¹ • raw r t
def functional (r : ℕ) (P : ℝ[X]) : Vec (2*r+1) :=
  fun j ↦ P.coeff j.val / rootBinom r j.val

theorem weight_pos (r : ℕ) (j : Fin (2*r+1)) : 0 < rootBinom r j.val := by
  apply Real.sqrt_pos_of_pos
  exact_mod_cast Nat.choose_pos (show j.val ≤ 2*r by omega)

theorem height_pos (r : ℕ) (t : ℝ) : 0 < height r t := by
  unfold height
  positivity

theorem at_point (t : ℝ) {P : ℝ[X]} (degree : P.natDegree ≤ 2*r) :
    dot (functional r P) (liftPoint r t) = (height r t)⁻¹ * P.eval t := by
  unfold liftPoint
  rw [mul_right, eval_eq_sum_range' (Nat.lt_succ_of_le degree)]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ P.coeff j * t^j)]
  refine sum_congr rfl ?_
  intro j _
  change P.coeff j.val / rootBinom r j.val * (rootBinom r j.val * t^j.val) = _
  rw [← mul_assoc,div_mul_cancel₀ _ (weight_pos r j).ne']

theorem raw_norm (r : ℕ) (t : ℝ) : dot (raw r t) (raw r t) = height r t ^ 2 := by
  unfold height
  rw [← pow_mul,mul_comm r 2,add_pow]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j ↦ (t^2)^j * 1^(2*r-j) * ((2*r).choose j : ℝ))]
  refine sum_congr rfl ?_
  intro j _
  unfold raw rootBinom
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity),one_pow,mul_one]
  ring

theorem lift_norm (r : ℕ) (t : ℝ) : dot (liftPoint r t) (liftPoint r t) = 1 := by
  rw [liftPoint,mul_left,mul_right,raw_norm]
  have hp := height_pos r t
  field_simp

def normal (r : ℕ) : Vec (2*r+1) := functional r ((X^2+1)^r)

theorem normal_dot (r : ℕ) (t : ℝ) : dot (normal r) (liftPoint r t) = 1 := by
  have deg : ((X^2+1 : ℝ[X])^r).natDegree ≤ 2*r := by
    rw [natDegree_pow,mul_comm 2]
    refine Nat.mul_le_mul_left r (natDegree_add_le_of_degree_le ?_ ?_)
    · simp
    · simp
  rw [normal,at_point t deg,eval_pow,eval_add,eval_pow,eval_X,eval_one]
  exact inv_mul_cancel₀ (height_pos r t).ne'

def separator (T : Probe n) : ℝ[X] := -∏ i ∈ T, (X - C (i.val:ℝ))^2

theorem separator_deg {T : Probe n} (size : T.card ≤ r) :
    (separator T).natDegree ≤ 2*r := by
  unfold separator
  rw [natDegree_neg]
  apply (natDegree_prod_le _ _).trans
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

theorem separator_zero {T : Probe n} {i : Fin n} (hi : i ∈ T) :
    (separator T).eval (i.val:ℝ) = 0 := by
  rw [separator,eval_neg,eval_prod,prod_eq_zero hi]
  · simp
  · simp

theorem separator_neg {T : Probe n} {i : Fin n} (hi : i ∉ T) :
    (separator T).eval (i.val:ℝ) < 0 := by
  rw [separator,eval_neg,eval_prod,neg_lt_zero]
  refine prod_pos fun j hj ↦ ?_
  have h : (i.val:ℝ) ≠ (j.val:ℝ) := by
    exact_mod_cast (show i.val ≠ j.val from fun e ↦ hi ((Fin.ext e : i = j).symm ▸ hj))
  rw [eval_pow,eval_sub,eval_X,eval_C]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr h)

/-- One fixed cosine codebook simultaneously realizes every nonempty subset through r. -/
theorem all_routes (hr : 0 < r) (hn : r < n) :
    ∃ v : Fin n → Vec (2*r), Universal v r := by
  let c := fun i : Fin n ↦ liftPoint r i.val
  apply remove_constant hr hn c (normal r) (fun i ↦ lift_norm r _) (fun i ↦ normal_dot r _)
  intro T _ bound
  refine ⟨functional r (separator T),?_⟩
  intro i hi j hj
  unfold c
  rw [at_point _ (separator_deg bound),at_point _ (separator_deg bound),
    separator_zero hi,mul_zero]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (height_pos _ _)) (separator_neg hj)

end LocalChoice.Geometry
