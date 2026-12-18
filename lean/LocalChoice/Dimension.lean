module

public import LocalChoice.DimUpper
public import LocalChoice.Uniform

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Geometry
variable {n d r t : ℕ}

/-- One set of distinct unit centroids for all exact probe counts. -/
theorem dimension_family (ht : 0 < t) (hr : t ≤ r) (hd : 2*t ≤ d) (hn : 2*r ≤ n) :
    ∃ c : Fin n → Vec d, Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
      ∀ p, t ≤ p → p+r ≤ n → ∀ B, vectorWorks c r B (fun k ↦ k=p) →
        n^(t-1) ≤ (8*r)^t * B := by
  have h := Intervals.many (n := n) (by omega : t-1+1 ≤ r) (by omega : 2*(t-1+1) ≤ d)
  rw [Nat.sub_add_cancel ht] at h
  by_cases large : 8*r ≤ n
  · exact h large
  obtain ⟨c,inj,norm,_⟩ := dimension_lower ht hr le_rfl hd hn
  refine ⟨c,inj,norm,?_⟩
  rintro p _ _ B ⟨l,_,_⟩
  let i : Fin n := ⟨0,by omega⟩
  have b : 1 ≤ B := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
    (l 0 ∅ i).isLt)
  calc
    n^(t-1) ≤ (8*r)^(t-1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (8*r)^t := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    _ ≤ _ := Nat.le_mul_of_pos_right _ b

/-- Dimension law. The upper scheme works for all probe sizes at once.
The hard codebook is independent of the size, but the lower bound even
applies to schemes specialized to a single size. -/
theorem dimension_law (hd : 2 ≤ d) (hr : 0 < r) (hn : 2*r ≤ n) :
    let t := min r (d/2)
    (∀ c : Fin n → Vec d, vectorWorks c r (cost r d * n^(t-1)) (fun _ ↦ True)) ∧
    (∃ c : Fin n → Vec d, Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
      ∀ p, t ≤ p → p+r ≤ n → ∀ B, vectorWorks c r B (fun k ↦ k=p) →
        n^(t-1) ≤ (8*r)^t * B) := by
  exact ⟨dimension_upper hd hr (by omega),dimension_family (by omega)
    (by omega) (by omega) hn⟩

end Geometry
end LocalChoice
