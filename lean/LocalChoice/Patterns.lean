module

public import LocalChoice.SmallCuts

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Shallow
variable {I : Type} [Fintype I] {d r : ℕ} {V : Space I} {b : I → ℝ} {T : Finset I}

def Above (V : Space I) (T : Finset I) : Prop :=
  ∃ x : ↥V, ∀ i ∈ T, ∀ j ∉ T, x.val j < x.val i

def signCost (r d : ℕ) := 2 * cutCost r d + (r+1)

/-- A nonzero cutoff allows one of just two affine charts. -/
theorem normalize (e : Above V T) :
    (∃ x : ↥V, Strict (fun _ ↦ 1) x.val T) ∨
    (∃ x : ↥V, Strict (fun _ ↦ -1) x.val T) := by
  obtain ⟨x,top⟩ := e
  by_cases nt : T.Nonempty
  · by_cases nc : Tᶜ.Nonempty
    · obtain ⟨i,mi,least⟩ := exists_min_image T x.val nt
      obtain ⟨j,mj,greatest⟩ := exists_max_image Tᶜ x.val nc
      obtain ⟨z,lower,upper⟩ := exists_between (top i mi j (mem_compl.mp mj))
      have part : ∃ z' : ℝ, x.val j < z' ∧ z' < x.val i ∧ z' ≠ 0 := by
        obtain ⟨u,lo,hi⟩ := exists_between lower
        by_cases zero : z = 0
        · exact ⟨u,lo,hi.trans upper,zero ▸ hi.ne⟩
        exact ⟨z,lower,upper,zero⟩
      obtain ⟨u,lu,hu,ne⟩ := part
      have ok (w : ℝ) (hw : 0 < w) : Strict (fun _ ↦ w*u) (w • x).val T := by
        intro k
        exact ⟨fun m ↦ mul_lt_mul_of_pos_left (hu.trans_le (least k m)) hw,
          fun m ↦ mul_lt_mul_of_pos_left ((greatest k (mem_compl.mpr m)).trans_lt lu) hw⟩
      rcases lt_or_gt_of_ne ne with neg|pos
      · right
        have h := ok (-u)⁻¹ (inv_pos.mpr (neg_pos.mpr neg))
        rw [inv_neg,neg_mul,inv_mul_cancel₀ ne] at h
        exact ⟨_,h⟩
      left
      simpa only [inv_mul_cancel₀ ne] using
        (show ∃ y : ↥V, Strict (fun _ ↦ u⁻¹*u) y.val T from ⟨_,ok _ (inv_pos.mpr pos)⟩)
    right
    refine ⟨0,fun i ↦ ⟨fun _ ↦ neg_one_lt_zero,fun h ↦ ?_⟩⟩
    exact (nc ⟨i,mem_compl.mpr h⟩).elim
  exact Or.inl ⟨0,fun i ↦ ⟨fun h ↦ (nt ⟨i,h⟩).elim,fun _ ↦ zero_lt_one⟩⟩

theorem patterns (m : 0 < Fintype.card I) (V : Space I) (rank : Module.finrank ℝ V ≤ d)
    (F : Finset (Finset I)) (small : ∀ T ∈ F, T.card ≤ r)
    (has : ∀ T ∈ F, Above V T) :
    F.card ≤ signCost r d * (Fintype.card I)^min r (d/2) := by
  unfold signCost
  rcases le_total r (d/2) with le|le
  · rw [min_eq_left le]
    exact (count_short m F small).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  rw [min_eq_right le]
  let G (u : ℝ) := F.filter fun T ↦ ∃ x : ↥V, Strict (fun _ ↦ u) x.val T
  have bound (u) : (G u).card ≤ cutCost r d * Fintype.card I^(d/2) :=
    count_strict m V rank (G u) (fun T h ↦ small T (mem_filter.mp h).1)
      (fun _ ↦ u) (fun T ↦ (mem_filter.mp T.property).2)
  have sub : F ⊆ G 1 ∪ G (-1) := by
    intro T mem
    rcases normalize (has T mem) with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,e⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (bound 1) (bound (-1))).trans ?_))
  rw [← two_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end Shallow
end LocalChoice
