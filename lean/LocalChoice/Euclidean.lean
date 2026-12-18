module
public import LocalChoice.Threshold
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice.Geometry

abbrev Vec (d : ℕ) := Fin d → ℝ

def dot {d : ℕ} (x y : Vec d) := ∑ j, x j * y j

variable {d n : ℕ} (x y z : Vec d) (a : ℝ)

theorem comm : dot x y = dot y x := by
  unfold dot
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp] theorem sub_left : dot (x-y) z = dot x z - dot y z := by
  simp [dot,sub_mul,sum_sub_distrib]

@[simp] theorem sub_right : dot z (x-y) = dot z x - dot z y := by
  simp [dot,mul_sub,sum_sub_distrib]

@[simp] theorem mul_left : dot (a • x) y = a * dot x y := by
  simp [dot,mul_sum,mul_assoc]

@[simp] theorem mul_right : dot y (a • x) = a * dot y x := by
  rw [comm,mul_left,comm x]

@[simp] theorem dot_zero : dot (0 : Vec d) y = 0 := by simp [dot]

theorem norm_pos {x : Vec d} (h : x ≠ 0) : 0 < dot x x := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! no
    exact h (funext no)
  exact sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨j,mem_univ _,mul_self_pos.mpr hj⟩

def unit (x : Vec d) := (Real.sqrt (dot x x))⁻¹ • x

theorem unit_norm {x : Vec d} (h : x ≠ 0) : dot (unit x) (unit x) = 1 := by
  have pos := norm_pos h
  have sq := Real.sq_sqrt pos.le
  have hp := Real.sqrt_pos_of_pos pos
  rw [unit,mul_left,mul_right]
  field_simp
  nlinarith

def reflect (x y : Vec d) := y - (2 * dot x y / dot x x) • x

theorem isometry : dot (reflect z x) (reflect z y) = dot x y := by
  by_cases zero : z = 0
  · simp [reflect,zero]
  simp only [reflect,sub_left,sub_right,mul_left,mul_right]
  rw [comm x z]
  have pos := norm_pos zero
  field_simp
  ring

theorem reflect_to {x y : Vec d} (eq : dot x x = dot y y) :
    reflect (x-y) x = y := by
  by_cases h : x = y
  · subst y; simp [reflect]
  have positive := norm_pos (sub_ne_zero.mpr h)
  have scale : 2 * dot (x-y) x / dot (x-y) (x-y) = 1 := by
    apply (div_eq_iff positive.ne').mpr
    simp only [sub_left,sub_right,comm y x]
    linarith
  rw [reflect,scale,one_smul,sub_sub_cancel]

def axis (d : ℕ) (s : ℝ) : Vec (d+1) := fun i ↦ if i = 0 then s else 0

@[simp] theorem axis_dot (s : ℝ) (y : Vec (d+1)) : dot (axis d s) y = s * y 0 := by
  simp [dot,axis,ite_mul]

def tail (x : Vec (d+1)) : Vec d := fun j ↦ x j.succ

theorem split_dot (x y : Vec (d+1)) : dot x y = x 0 * y 0 + dot (tail x) (tail y) :=
  Fin.sum_univ_succ (fun i ↦ x i * y i)

def Top (c : Fin n → Vec d) (z : Vec d) (T : Probe n) : Prop :=
  ∀ i ∈ T, ∀ j ∉ T, dot z (c j) < dot z (c i)

structure Universal (c : Fin n → Vec d) (r : ℕ) : Prop where
  norm : ∀ i, dot (c i) (c i) = 1
  route : ∀ T : Probe n, T.Nonempty → T.card ≤ r →
    ∃ q, dot q q = 1 ∧ Top c q T

end LocalChoice.Geometry
