module

public import LocalChoice.SplitRoots

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry Polynomial Match
variable {n m d r k s B : ℕ}

open Filter Topology

def numerator (r : ℕ) (e : ℝ) (A : ℝ[X]) :=
  -(C (2*e) * (root r * A) + C (e^2) * A^2)

theorem fit (hr : 0<r) (hk : 0<k) (kr : k≤r) {A : ℝ[X]}
    (deg : A.natDegree<k) (e : ℝ) : (numerator r e A).natDegree ≤ r+k-1 := by
  rw [numerator,natDegree_neg]
  apply natDegree_add_le_of_degree_le
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [root_deg];omega
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow]
  omega

def limitScore (r d : ℕ) (A : ℝ[X]) (e : ℝ) (i : Fin n) :=
  -((scaled r e i + A.eval (node r e i))^2 + e^2 * tailPower r d (node r e i)) /
    (1 + radius r d e (node r e i))

theorem exact_score (hr : 0<r) (rd : r≤d) (A : ℝ[X]) (e : ℝ) (i : Fin n) :
    comparison r d e (numerator r e A) (-1) (node r e i) =
    e^2 * limitScore r d A e i := by
  rw [comparison,numerator,eval_neg,eval_add,eval_mul,eval_C,eval_mul,eval_mul,eval_C,
    eval_pow,limitScore,split hr rd,scale_root hr]
  rw [← mul_div_assoc]
  congr 1
  ring

theorem continuous_score (hr : 0<r) (rd : r≤d) (A : ℝ[X]) (i : Fin n) :
    Continuous fun e ↦ limitScore r d A e i := by
  have tail : Continuous fun e ↦ tailPower r d (node r e i) := by
    unfold tailPower
    apply continuous_finsetSum
    intro j _
    by_cases h : j.val+1=r
    · simp [h,continuous_const]
    simp only [ite_eq_right h]
    exact (cont_node r i).pow _ |>.pow _
  have rad : Continuous fun e ↦ radius r d e (node r e i) := by
    simp only [split hr rd]
    exact (((root r).continuous.comp (cont_node r i)).pow _).add
      ((continuous_id.pow _).mul tail)
  exact Continuous.div ((((cont_scaled r i).add (A.continuous.comp (cont_node r i))).pow 2).add
    ((continuous_id.pow 2).mul tail)).neg (continuous_const.add rad)
    (fun e ↦ (denom _ _ _ _).ne')

theorem initial (hr : 0<r) (rd : r≤d) (a : Row k m) (i : Fin n) :
    limitScore r d (poly a) 0 i =
      -((evaluate a (group r i):ℝ) - localValue r i)^2 := by
  rw [limitScore,split hr rd,scale_root hr,scaled_zero,at_zero,eval_real]
  ring

theorem comparison_eventually (hr : 0<r) (hn : 2*r+6 ≤ n) (rd : r≤d)
    (a : Message n r k) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ i ∈ row hr hn a, ∀ j ∉ row hr hn a,
      limitScore r d (poly a) e j < limitScore r d (poly a) e i := by
  refine eventually_all.mpr fun i ↦ ?_
  by_cases mi : i ∈ row hr hn a
  · suffices s : ∀ᶠ e in 𝓝 (0:ℝ), ∀ j ∉ row hr hn a,
        limitScore r d (poly a) e j < limitScore r d (poly a) e i from s.mono fun _ h _ ↦ h
    refine eventually_all.mpr fun j ↦ ?_
    by_cases mj : j ∈ row hr hn a
    · exact Eventually.of_forall fun _ z ↦ (z mj).elim
    have hit := (row_iff hr hn a i).mp mi
    have miss := mt (row_iff hr hn a j).mpr mj
    have strict : limitScore r d (poly a) 0 j < limitScore r d (poly a) 0 i := by
      rw [initial hr rd,initial hr rd,hit,sub_self,zero_pow (by decide : 2≠0),neg_zero,neg_lt_zero]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast miss))
    have ev := ((continuous_score hr rd _ j).tendsto 0).eventually_lt
      ((continuous_score hr rd _ i).tendsto 0) strict
    exact ev.mono fun _ h _ ↦ h
  exact Eventually.of_forall fun _ z ↦ (mi z).elim

end Evaluation
end LocalChoice
