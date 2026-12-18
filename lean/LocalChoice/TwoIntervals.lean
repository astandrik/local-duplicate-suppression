module

public import LocalChoice.Independence

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Blocks
open Geometry Intervals Match
variable {n m r B q a b l p : ℕ}

open Polynomial

theorem curves (dis : Disjoint (seg n a l) (seg n b p)) :
    ∃ x, Top (fun i : Fin n ↦ liftPoint 2 i.val) x (seg n a l ∪ seg n b p) := by
  let P := -(fence a l * fence b p)
  have deg : P.natDegree ≤ 2*2 := by
    have two (x y) : (fence x y).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by rw [natDegree_X_sub_C,natDegree_X_sub_C])
    rw [show P = -(fence a l * fence b p) from rfl,natDegree_neg]
    exact natDegree_mul_le.trans (Nat.add_le_add (two a l) (two b p))
  refine ⟨functional _ P,?_⟩
  intro i mi j mj
  have inside : 0 < P.eval (i.val:ℝ) := by
    rw [show P = -(fence a l * fence b p) from rfl,eval_neg,neg_pos,eval_mul]
    rcases mem_union.mp mi with h|h
    · exact mul_neg_of_neg_of_pos (in_fence h) (out_fence (disjoint_left.mp dis h))
    exact mul_neg_of_pos_of_neg (out_fence (disjoint_right.mp dis h)) (in_fence h)
  have outside : P.eval (j.val:ℝ) < 0 := by
    rw [show P = -(fence a l * fence b p) from rfl,eval_neg,neg_lt_zero,eval_mul]
    exact mul_pos (out_fence (fun h ↦ mj (mem_union_left _ h)))
      (out_fence (fun h ↦ mj (mem_union_right _ h)))
  rw [at_point _ deg,at_point _ deg]
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr (height_pos _ _)) outside).trans
    (mul_pos (inv_pos.mpr (height_pos _ _)) inside)

def routing (c : Fin n → Vec 4) : Prop :=
  ∀ a l b p, Disjoint (seg n a l) (seg n b p) →
    (seg n a l ∪ seg n b p).Nonempty → (seg n a l ∪ seg n b p).card < n →
    Route c (seg n a l ∪ seg n b p)

theorem system (hn : 1<n) :
    ∃ c : Fin n → Vec 4, Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧ routing c := by
  let v := fun i : Fin n ↦ liftPoint 2 i.val
  have single (i : Fin n) : ∃ x, Top v x {i} := by
    simpa only [alone,union_empty] using
      (Intervals.cut i.val 1 (∅ : Probe n) (by simp : (∅ : Probe n).card ≤ 1))
  obtain ⟨c,norm,move⟩ := project_order (d := 4) hn v (normal 2)
    (fun i ↦ lift_norm _ _) (fun i ↦ normal_dot _ _) single
  refine ⟨c,?_,norm,fun _ _ _ _ dis live small ↦ move _ live small (curves dis)⟩
  intro i j eq
  by_contra ne
  obtain ⟨u,_,top⟩ := move {i} (singleton_nonempty _) (by simpa) (single i)
  have lt := top i (mem_singleton_self _) j (by simpa using Ne.symm ne)
  rw [eq] at lt
  exact lt_irrefl _ lt

end Blocks
end LocalChoice
