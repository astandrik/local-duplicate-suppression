module

public import LocalChoice.BlockMeasure

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Blocks
open Geometry Intervals Match
variable {n m r B q a b l p : ℕ}

theorem block_bound {c : Fin n → Vec 4} (route : routing c)
    (rn : r < n) (qr : q < r) (two : r ≤ 2*q)
    (works : vectorWorks c r B (fun s ↦ s=n-q)) : n/q ≤ 2^(q*B) := by
  have pos : 0<q := by omega
  have : Nonempty (Fin (n/q)) := ⟨⟨0,(Nat.le_div_iff_mul_le pos).mpr (by omega)⟩⟩
  let W (i : Fin (n/q)) := seg n (i.val*q) q
  have room (i : Fin (n/q)) : i.val*q + q ≤ n := by
    rw [← Nat.succ_mul]
    exact (Nat.le_div_iff_mul_le pos).mp i.isLt
  have size (i) : (W i).card = q := seg_count (room i)
  have apart (i j) (lt : i < j) : Disjoint (W i) (W j) := by
    have le : i.val*q + q ≤ j.val*q := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ lt
    exact disjoint_left.mpr fun _ mi mj ↦
      ((mem_seg.mp mi).2.trans_le le).not_ge (mem_seg.mp mj).1
  have query (i) : Route c (W i)ᶜ := by
    have empty : seg n 0 0 = ∅ := by ext;simp
    have data : Route c (W i) := by
      have h := route (i.val*q) q 0 0
      rw [empty, union_empty] at h
      exact h (by simp) (card_pos.mp (by rw [seg_count (room i)];omega))
        (by rw [seg_count (room i)];omega)
    exact negate data
  have pair (i j : Fin (n/q)) (ne : i≠j) :
      ∃ T ⊆ W i ∪ W j, T.card = r ∧ Route c T := by
    let Z := seg n (j.val*q) (r-q)
    have zsize : Z.card = r-q := seg_count (by have := room j;omega)
    have sub : Z ⊆ W j := by
      intro k m
      obtain ⟨h,w⟩ := mem_seg.mp m
      exact mem_seg.mpr ⟨h,by omega⟩
    have dis : Disjoint (W i) (W j) := by
      rcases lt_or_gt_of_ne ne with h|h
      · exact apart _ _ h
      exact (apart _ _ h).symm
    have sep := dis.mono_right sub
    have count : (W i ∪ Z).card = r := by
      rw [card_union_of_disjoint sep,size,zsize]
      omega
    exact ⟨_,union_subset_union (Subset.refl _) sub,count,
      route _ _ _ _ sep (card_pos.mp (by rw [count]; omega)) (count.trans_lt rn)⟩
  simpa only [Fintype.card_fin] using group_count qr W size query pair works

/-- In four dimensions, a single codebook realizes the two-block obstruction. -/
theorem dim_four (hn : 1<n) :
    ∃ c : Fin n → Vec 4, Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
      ∀ r q B, r < n → q < r → r ≤ 2*q →
        vectorWorks c r B (fun s ↦ s=n-q) → n/q ≤ 2^(q*B) := by
  obtain ⟨c,inj,norm,route⟩ := system hn
  exact ⟨c,inj,norm,fun _ _ _ ↦ block_bound route⟩

end Blocks
end LocalChoice
