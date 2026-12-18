module

public import LocalChoice.Design

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry Polynomial Match
variable {n m d r k s B : ℕ}

def root (r : ℕ) : ℝ[X] := ∏ j : Fin r, (X - C (j.val:ℝ))

theorem root_deg (r) : (root r).natDegree = r := by
  unfold root
  rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,sum_const,card_fin,smul_eq_mul,mul_one]

theorem root_coeff (r) : (root r).coeff r = 1 := by
  have e := (monic_prod_X_sub_C (fun j : Fin r ↦ (j.val:ℝ)) univ).coeff_natDegree
  change (root r).coeff (root r).natDegree = 1 at e
  rwa [root_deg] at e

def plain (r j : ℕ) (z : ℝ) :=
  if j=r then (root r).eval z else z^j

def weight (r j : ℕ) (e : ℝ) := if j=r then 1 else e^2

def Y (r d : ℕ) (e z : ℝ) : Vec d :=
  fun j ↦ weight r (j.val+1) e * plain r (j.val+1) z

def adjust (r : ℕ) (P : ℝ[X]) := P + C (P.coeff r)* (X^r - root r)

theorem corrected (P : ℝ[X]) (r : ℕ) : (adjust r P).coeff r = P.coeff r := by
  rw [adjust,coeff_add,coeff_C_mul,coeff_sub,coeff_X_pow,root_coeff]
  simp

theorem coefficients (hr : 0<r) (rd : r≤d) (P : ℝ[X]) (deg : P.natDegree ≤ d)
    (x : ℝ) :
    (∑ j : Fin d, (adjust r P).coeff (j.val+1)*plain r (j.val+1) x) +
      (adjust r P).coeff 0 = P.eval x := by
  let Q := adjust r P
  have lim : Q.natDegree ≤ d := by
    apply natDegree_add_le_of_degree_le deg
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (by rw [natDegree_X_pow,root_deg,max_self];exact rd))
  have val : (∑ j : Fin d, Q.coeff (j.val+1)*x^(j.val+1)) + Q.coeff 0 = Q.eval x := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le lim),sum_range_succ',pow_zero,mul_one,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ Q.coeff (j+1)*x^(j+1))]
  let w := P.coeff r * ((root r).eval x-x^r)
  have step (j : Fin d) : Q.coeff (j.val+1)*plain r (j.val+1) x =
      Q.coeff (j.val+1)*x^(j.val+1) + if j.val+1=r then w else 0 := by
    unfold plain
    by_cases eq : j.val+1=r
    · rw [eq,ite_eq_left rfl,ite_eq_left rfl]
      unfold Q w
      rw [corrected]
      ring
    simp only [ite_eq_right eq,add_zero]
  have single : (∑ j : Fin d, if j.val+1=r then w else 0) = w := by
    rw [sum_eq_single (⟨r-1,by omega⟩ : Fin d)]
    · exact ite_eq_left (Nat.sub_add_cancel hr)
    · intro j _ ne
      exact ite_eq_right (fun h ↦ ne (Fin.ext (by dsimp;omega)))
    simp
  change (∑ j : Fin d, Q.coeff (j.val+1)*plain r (j.val+1) x) + Q.coeff 0 = _
  simp only [step,sum_add_distrib,single]
  rw [add_right_comm,val]
  unfold Q adjust w
  rw [eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_C]
  ring

def radius (r d : ℕ) (e z : ℝ) := dot (Y r d e z) (Y r d e z)

def tailPower (r d : ℕ) (z : ℝ) :=
  ∑ j : Fin d, if j.val+1 = r then (0:ℝ) else (z^(j.val+1))^2

theorem split (hr : 0<r) (rd : r≤d) (e x : ℝ) :
    radius r d e x = ((root r).eval x)^2 + e^4 * tailPower r d x := by
  let i : Fin d := ⟨r-1,by omega⟩
  have idx (j : Fin d) : j.val+1=r ↔ j=i := by unfold i;rw [Fin.ext_iff];dsimp;omega
  have eq (j : Fin d) : Y r d e x j * Y r d e x j =
      (if j=i then ((root r).eval x)^2 else 0) +
        e^4 * (if j.val+1=r then 0 else (x^(j.val+1))^2) := by
    simp only [Y,weight,plain,idx]
    by_cases z : j=i <;> simp only [z,ite_true,ite_false] <;> ring
  unfold radius dot tailPower
  simp only [eq,sum_add_distrib,← mul_sum,Fintype.sum_ite_eq']

end Evaluation
end LocalChoice
