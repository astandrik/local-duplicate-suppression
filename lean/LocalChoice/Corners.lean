module

public import LocalChoice.Observed

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

open Match Intervals
abbrev Toggle (t : ℕ) := Fin t → Bool
abbrev Test (t m : ℕ) := Row t m × Toggle t

def indexSum (x : Row t m) := ∑ i, (x i).val

theorem even_sum (ht : 0 < t) : ∑ _ : Toggle t, (1 : Bit) = 0 := by
  have even : (2:Bit) = 0 := by decide
  simp [Toggle,even,zero_pow ht.ne']

theorem corners (ht : 0 < t)
    (C : Row t m → Probe n) (Q : Test t m → Probe n)
    (f : Row t m → Row t m → Fin t → Bool → Bit)
    (fact : ∀ x y z, meet (C x) (Q (y,z)) = 1 - ∏ i, f x y i (z i))
    (upper : ∀ x y i, x i < y i → ∑ u, f x y i u = 0)
    (diag : ∀ x i, ∑ u, f x x i u = 1) :
    Independent C Q := by
  intro w zero x
  by_contra neq
  obtain ⟨y,hy,last⟩ := exists_max_image (univ.filter fun x ↦ w x ≠ 0) indexSum
    ⟨x,mem_filter.mpr ⟨mem_univ _,neq⟩⟩
  have step (a) : ∑ z : Toggle t, meet (C a) (Q (y,z)) =
      0 - ∏ i, ∑ u, f a y i u := by
    simp only [fact,sum_sub_distrib,even_sum ht]
    rw [Fintype.prod_sum]
  have earlier (a) (ha : a ≠ y) (nz : w a ≠ 0) : ∃ i, a i < y i := by
    by_contra! none
    have small := last _ (mem_filter.mpr ⟨mem_univ a,nz⟩)
    apply (not_lt_of_ge small)
    unfold indexSum
    apply sum_lt_sum (f := fun i ↦ (y i).val) (g := fun i ↦ (a i).val) (fun i _ ↦ none i)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    exact ⟨i,mem_univ _,(lt_of_le_of_ne (none i) (Ne.symm hi) : y i < a i)⟩
  have h : ∑ z : Toggle t, ∑ a, w a * meet (C a) (Q (y,z)) = 0 :=
    sum_eq_zero fun z _ ↦ zero (y,z)
  rw [sum_comm,sum_eq_single y] at h
  · simp only [← mul_sum,step,diag,prod_const_one] at h
    rw [zero_sub,mul_neg,mul_one,neg_eq_zero] at h
    exact (mem_filter.mp hy).2 h
  · intro a _ ne
    by_cases nz : w a = 0
    · simp [nz]
    obtain ⟨i,less⟩ := earlier a ne nz
    rw [← mul_sum,step,prod_eq_zero (mem_univ i) (upper a y i less),sub_zero,mul_zero]
  simp

def binary (P : Prop) [Decidable P] : Bit := if P then 1 else 0

theorem miss_product {U V : Probe n} (P : Fin t → Prop) [DecidablePred P]
    (eq : ¬(U ∩ V).Nonempty ↔ ∀ j, P j) :
    meet U V = 1 - ∏ j, binary (P j) := by
  by_cases hit : (U ∩ V).Nonempty
  · obtain ⟨j,miss⟩ : ∃ j, ¬ P j := not_forall.mp (mt eq.mpr (not_not.mpr hit))
    rw [meet,ite_eq_left hit,prod_eq_zero (mem_univ j) (show binary (P j) = 0 from
      ite_eq_right miss),sub_zero]
  have all := eq.mp hit
  simp [meet,hit,binary,all]

end Regular
end LocalChoice
