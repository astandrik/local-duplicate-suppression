module

public import LocalChoice.Dimension

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Boundary
open Geometry
variable {n k r m d B : ℕ}

open Polynomial

def zeros (z : Fin n → ℝ) (T : Probe n) := (∏ i ∈ T, (X-C (z i)))^2
def short (k : ℕ) (z : Fin n → ℝ) (T : Probe n) := (X:ℝ[X])^(2*(k+1)) - zeros z T

variable {z : Fin n → ℝ} {T : Probe n}

theorem degree (z : Fin n → ℝ) (T : Probe n) :
    (zeros z T).natDegree = 2 * T.card := by
  rw [zeros,natDegree_pow,natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)]
  simp

theorem on {i} (m : i ∈ T) : (zeros z T).eval (z i) = 0 := by
  unfold zeros
  rw [eval_pow,eval_prod,prod_eq_zero m]
  · norm_num
  simp

theorem off (distinct : Function.Injective z) {i} (m : i ∉ T) :
    0 < (zeros z T).eval (z i) := by
  unfold zeros
  rw [eval_pow,eval_prod]
  apply sq_pos_of_ne_zero
  apply prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (distinct.ne (fun e ↦ m (e.symm ▸ hj)))

theorem vanish (z : Fin n → ℝ) (size : T.card = k+1) (sum : ∑ i ∈ T, z i = 0) :
    (short k z T).natDegree ≤ 2*k := by
  have deg : (zeros z T).natDegree = 2*(k+1) := by rw [degree,size]
  have monic : (zeros z T).Monic := (monic_prod_X_sub_C z T).pow _
  have lead : (zeros z T).coeff (2*(k+1)) = 1 := deg ▸ monic.coeff_natDegree
  have second : (zeros z T).nextCoeff = 0 := by
    unfold zeros
    rw [(monic_prod_X_sub_C z T).nextCoeff_pow,Monic.nextCoeff_prod _ _
      (fun i _ ↦ monic_X_sub_C _)]
    simp only [nextCoeff_X_sub_C,sum_neg_distrib,sum,neg_zero,smul_zero]
  rw [nextCoeff_of_natDegree_pos (by omega),deg] at second
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [short,coeff_sub,coeff_X_pow]
  rcases show j=2*(k+1)-1 ∨ j=2*(k+1) ∨ 2*(k+1)<j by omega with rfl|rfl|large
  · rw [ite_eq_right (by omega),second,sub_zero]
  · rw [ite_eq_left rfl,lead,sub_self]
  rw [ite_eq_right large.ne',coeff_eq_zero_of_natDegree_lt (deg.trans_lt large),sub_zero]

end Boundary
end LocalChoice
