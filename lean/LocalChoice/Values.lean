module

public import LocalChoice.OddPower
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry Polynomial Match
variable {n m d r k s B : ℕ}

def poly (a : Row k m) : ℝ[X] := ∑ j, C ((a j).val:ℝ) * X^j.val
def evaluate (a : Row k m) (i : ℕ) : ℕ := ∑ j, (a j).val * i^j.val

theorem eval_real (a : Row k m) (i : ℕ) :
    (poly a).eval (i:ℝ) = evaluate a i := by
  simp [poly,eval_finsetSum,evaluate]

theorem coeff (a : Row k m) (i : Fin k) : (poly a).coeff i.val = (a i).val := by
  simp only [poly,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    exact ite_eq_right (fun e ↦ ne (Fin.ext e.symm))
  simp

theorem low (hk : 0<k) (a : Row k m) : (poly a).natDegree < k := by
  apply lt_of_le_of_lt _ (show k-1<k by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem unique {a b : Row k m} (hk : 0<k) (P : Finset (Fin n))
    (size : k ≤ P.card) (v : Fin n → ℕ) (inj : Set.InjOn v P)
    (eq : ∀ i ∈ P, evaluate a (v i) = evaluate b (v i)) : a=b := by
  have real : Set.InjOn (fun i ↦ (v i:ℝ)) P := by
    intro i hi j hj he
    change (v i:ℝ) = (v j:ℝ) at he
    exact inj hi hj (by exact_mod_cast he)
  have deg (u : Row k m) : (poly u).degree < P.card := by
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (low hk u).trans_le size)
  have same := eq_of_degrees_lt_of_eval_index_eq P real (deg a) (deg b)
    (fun i h ↦ by simp only [eval_real,eq i h])
  funext j
  have h : ((a j).val:ℝ) = (b j).val := by rw [← coeff a,← coeff b,same]
  exact Fin.ext (by exact_mod_cast h)

def budget (r k : ℕ) := 1 + ∑ j : Fin k, r^j.val
def volume (r k : ℕ) := 4*r*budget r k
def alphabet (n r k : ℕ) := n / volume r k + 1

def group (r : ℕ) (i : Fin n) : ℕ := i.val%r
def localValue (r : ℕ) (i : Fin n) : ℕ := i.val/r

theorem addr_inj {i j : Fin n} (same : group r i = group r j)
    (loc : localValue r i = localValue r j) : i=j := by
  have hi := Nat.mod_add_div i.val r
  unfold group at same
  unfold localValue at loc
  rw [same,loc,Nat.mod_add_div] at hi
  exact Fin.ext hi.symm

theorem safe (hr : 0<r) (hn : 2*r+6 ≤ n)
    (a : Row k (alphabet n r k)) (i : Fin r) :
    evaluate a i.val * r + i.val < n-4 := by
  let u := n/volume r k
  have eval : evaluate a i.val ≤ u * budget r k := by
    have lim (j : Fin k) : (a j).val ≤ u := Nat.le_of_lt_succ (a j).isLt
    unfold evaluate budget
    rw [mul_add, mul_sum]
    exact (sum_le_sum (s := univ) (fun j _ ↦ Nat.mul_le_mul (lim j)
      (Nat.pow_le_pow_left i.isLt.le j.val))).trans (Nat.le_add_left _ _)
  have h : 4 * (u * budget r k * r) ≤ n := by
    rw [show 4*(u * budget r k * r) = volume r k * (n / volume r k) by
      change 4*(u * budget r k * r) = 4*r*budget r k*u
      ring]
    exact Nat.mul_div_le _ _
  have := Nat.mul_le_mul_right r eval
  omega

end Evaluation
end LocalChoice
