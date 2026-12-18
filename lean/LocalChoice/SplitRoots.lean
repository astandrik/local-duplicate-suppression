module

public import LocalChoice.Embedding

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry Polynomial Match
variable {n m d r k s B : ℕ}

open Filter Topology

def g (hr : 0<r) (i : Fin n) : Fin r := ⟨group r i,Nat.mod_lt _ hr⟩

def rest (r u : ℕ) : ℝ[X] :=
  ∏ j ∈ (univ : Finset (Fin r)).filter (fun j ↦ j.val≠u), (X - C (j.val:ℝ))

theorem product (j : Fin r) :
    root r = (X-C (j.val:ℝ)) * rest r j.val := by
  have h : (univ : Finset (Fin r)).filter (fun i ↦ i.val ≠ j.val) = univ.erase j := by
    ext i
    simp [Fin.ext_iff]
  rw [root,rest,h]
  exact (mul_prod_erase _ _ (mem_univ j)).symm

theorem nonzero (r u : ℕ) : (rest r u).eval (u:ℝ) ≠ 0 := by
  rw [rest,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i mi
  rw [eval_sub,eval_X,eval_C]
  apply sub_ne_zero.mpr
  exact_mod_cast (Ne.symm (mem_filter.mp mi).2)

def slope (r : ℕ) (i : Fin n) :=
  -(localValue r i:ℝ) / (rest r (group r i)).eval (group r i:ℝ)

def node (r : ℕ) (e : ℝ) (i : Fin n) := (group r i:ℝ) + e * slope r i

def scaled (r : ℕ) (e : ℝ) (i : Fin n) :=
  slope r i * (rest r (group r i)).eval (node r e i)

@[simp] theorem at_zero (i : Fin n) : node r 0 i = (group r i:ℝ) := by simp [node]

@[simp] theorem scaled_zero (i : Fin n) : scaled r 0 i = -(localValue r i:ℝ) := by
  rw [scaled,at_zero,slope,div_mul_cancel₀ _ (nonzero _ _)]

theorem scale_root (hr : 0<r) (e : ℝ) (i : Fin n) :
    (root r).eval (node r e i) = e * scaled r e i := by
  have factor : root r = (X-C (group r i:ℝ)) * rest r (group r i) := product (g hr i)
  rw [factor,eval_mul,eval_sub,eval_X,eval_C,scaled]
  have step : node r e i - (group r i:ℝ) = e*slope r i := by simp [node]
  rw [step,mul_assoc]

theorem cont_node (r) (i : Fin n) : Continuous fun e ↦ node r e i := by
  unfold node
  fun_prop

theorem cont_scaled (r) (i : Fin n) : Continuous fun e ↦ scaled r e i :=
  continuous_const.mul ((rest _ _).continuous.comp (cont_node r i))

theorem distinct (r n : ℕ) : ∀ᶠ e in 𝓝[>] (0:ℝ), Function.Injective (node (n := n) r e) := by
  unfold Function.Injective
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases same : group r i = group r j
  · filter_upwards [show ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e from self_mem_nhdsWithin] with e pos
    intro eq
    apply addr_inj same
    have h₁ : slope r i = slope r j := by
      unfold node at eq
      rw [same] at eq
      exact mul_left_cancel₀ pos.ne' (add_left_cancel eq)
    have h₂ : (localValue r i:ℝ) = localValue r j := by
      unfold slope at h₁
      rw [same] at h₁
      exact neg_injective (div_left_inj₀ (nonzero _ _) |>.mp h₁)
    exact_mod_cast h₂
  have ne : node r 0 i - node r 0 j ≠ 0 := by
    rw [at_zero,at_zero]
    exact sub_ne_zero.mpr (by exact_mod_cast same)
  have stable := (((cont_node r i).sub (cont_node r j)).tendsto 0).eventually_ne ne
  exact (stable.filter_mono nhdsWithin_le_nhds).mono fun _ h eq ↦
    (h (sub_eq_zero.mpr eq)).elim

end Evaluation
end LocalChoice
