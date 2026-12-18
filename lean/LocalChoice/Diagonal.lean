module

public import LocalChoice.Intervals

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Intervals
open Geometry
variable {n m d h r p B a l : ℕ}

open Match

abbrev Index (h m : ℕ) := Fin m × Row h m
def Full {X : Type} [Fintype X] (K : X → X → Bit) :=
  ∀ w : X → Bit, (∀ y, ∑ x, w x * K x y = 0) → ∀ x, w x = 0

theorem diagonal {X : Type} [Fintype X] [DecidableEq X] (D : X → X → Bit)
    (orth : ∀ x z, ∑ y, D x y * D z y = if x=z then 1 else 0) : Full D := by
  intro w zero z
  have recov : ∑ y, (∑ x, w x * D x y) * D z y = w z := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,orth]
    simp [mul_ite]
  simpa only [zero,zero_mul,sum_const_zero] using recov.symm

theorem unit_full {X : Type} [Fintype X] [DecidableEq X] :
    Full (fun x y : X ↦ if x=y then 1 else 0) := by
  intro w h z
  simpa [mul_ite] using h z

/-- Recover a nonzero coefficient in the last nonzero block. -/
theorem triangular (D : Row h m → Row h m → Bit)
    (K : Index h m → Index h m → Bit) (nonsing : Full D)
    (above : ∀ i j, i < j → ∀ u v, K (i,u) (j,v) = 0)
    (diag : ∀ i u v, K (i,u) (i,v) = D u v) : Full K := by
  intro w zero x
  by_contra ne
  let S := univ.filter fun x ↦ w x ≠ 0
  obtain ⟨⟨a,u⟩,ma,last⟩ := exists_max_image S Prod.fst
    ⟨x,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  apply (mem_filter.mp ma).2
  apply nonsing (fun y ↦ w (a,y)) _ u
  intro v
  have hz := zero (a,v)
  rw [Fintype.sum_prod_type,sum_eq_single a] at hz
  · simpa only [diag] using hz
  · intro i _ neq
    apply sum_eq_zero
    intro z _
    by_cases nw : w (i,z) = 0
    · rw [nw,zero_mul]
    have le : i ≤ a := last (i,z) (mem_filter.mpr ⟨mem_univ _,nw⟩)
    rw [above _ _ (lt_of_le_of_ne le neq),mul_zero]
  · simp

theorem rank_le {X : Type} [Fintype X] (K : X → X → Bit) (nondeg : Full K)
    (A D : X → Fin n × Fin B → Bit) (f : ∀ x y, ∑ j, A x j * D y j = K x y) :
    Fintype.card X ≤ n * B := by
  let enc (w : X → Bit) (j : Fin n × Fin B) := ∑ x, w x * A x j
  have form (w) (y) : ∑ j, enc w j * D y j = ∑ x, w x * K x y := by
    simp only [enc, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, f]
  have inject : Function.Injective enc := by
    intro w v eq
    have kill (y) : ∑ x, (w x - v x) * K x y = 0 := by
      simp only [sub_mul,sum_sub_distrib]
      rw [← form,← form v,eq,sub_self]
    exact funext fun x ↦ sub_eq_zero.mp (nondeg (fun z ↦ w z - v z) kill x)
  have cap := Fintype.card_le_of_injective enc inject
  simp only [Fintype.card_fun,Bit,ZMod.card,Fintype.card_prod,Fintype.card_fin] at cap
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap

end Intervals
end LocalChoice
