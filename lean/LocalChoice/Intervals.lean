module

public import LocalChoice.DimLower

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Intervals
open Geometry
variable {n m d h r p B a l : ℕ}

def seg (n a l : ℕ) : Probe n := univ.filter fun i ↦ a ≤ i.val ∧ i.val < a+l

@[simp] theorem mem_seg {i : Fin n} : i ∈ seg n a l ↔ a ≤ i.val ∧ i.val < a+l := by
  simp [seg]

theorem seg_count (room : a+l ≤ n) : (seg n a l).card = l := by
  have under (i) (hi : i ∈ Ico a (a+l)) : i < n :=
    (mem_Ico.mp hi).2.trans_le room
  have eq : seg n a l = (Ico a (a+l)).attachFin under := by
    ext i
    rw [mem_seg,mem_attachFin,mem_Ico]
  rw [eq,card_attachFin,Nat.card_Ico,Nat.add_sub_cancel_left]

theorem alone (i : Fin n) : seg n i.val 1 = {i} := by
  ext j
  rw [mem_singleton,mem_seg,Fin.ext_iff]
  omega

open Polynomial

def fence (a l : ℕ) : ℝ[X] :=
  (X - C ((a:ℝ) - 1/2)) * (X - C (((a+l:ℕ):ℝ) - 1/2))

theorem in_fence {i : Fin n} (hi : i ∈ seg n a l) : (fence a l).eval (i.val:ℝ) < 0 := by
  have h₁ : (a:ℝ) ≤ i.val := by exact_mod_cast (mem_seg.mp hi).1
  have h₂ : (i.val:ℝ)+1 ≤ ((a+l:ℕ):ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (mem_seg.mp hi).2
  rw [fence,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

theorem out_fence {i : Fin n} (hi : i ∉ seg n a l) : 0 < (fence a l).eval (i.val:ℝ) := by
  rw [fence,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C]
  rw [mem_seg] at hi
  have le : (a:ℝ) ≤ ((a+l:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right a l
  by_cases h : a ≤ i.val
  · have h' : ((a+l:ℕ):ℝ) ≤ i.val := by
      exact_mod_cast le_of_not_gt (fun k ↦ hi ⟨h,k⟩)
    exact mul_pos (by linarith) (by linarith)
  · have h' : (i.val:ℝ)+1 ≤ a := by exact_mod_cast Nat.lt_of_not_ge h
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem cut (a l) (T : Probe n) (size : T.card ≤ h) :
    ∃ q, Top (fun i : Fin n ↦ liftPoint (h+1) i.val) q (seg n a l ∪ T) := by
  let P := fence a l * separator T
  have deg : P.natDegree ≤ 2*(h+1) := by
    apply natDegree_mul_le.trans
    have bd : (fence a l).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by rw [natDegree_X_sub_C,natDegree_X_sub_C])
    have := separator_deg size
    omega
  refine ⟨functional (h+1) P,?_⟩
  intro i hi j hj
  have pn : 0 ≤ P.eval (i.val:ℝ) := by
    unfold P
    rw [eval_mul]
    by_cases m : i ∈ T
    · rw [separator_zero m,mul_zero]
    · exact mul_nonneg_of_nonpos_of_nonpos
        (in_fence ((mem_union.mp hi).resolve_right m)).le (separator_neg m).le
  have qn : P.eval (j.val:ℝ) < 0 := by
    unfold P
    rw [eval_mul]
    exact mul_neg_of_pos_of_neg (out_fence (fun m ↦ hj (mem_union_left _ m)))
      (separator_neg (fun m ↦ hj (mem_union_right _ m)))
  rw [at_point _ deg,at_point _ deg]
  exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (inv_pos.mpr (height_pos _ _)) qn)
    (mul_nonneg (inv_pos.mpr (height_pos _ _)).le pn)

def Route (c : Fin n → Vec d) (T : Probe n) :=
  ∃ q, dot q q = 1 ∧ Top c q T

def System (c : Fin n → Vec d) (h : ℕ) : Prop :=
  ∀ (a l) (T : Probe n), T.card ≤ h → 0 < l → a+l ≤ n → l+h < n →
    Route c (seg n a l ∪ T)

theorem ordered (hn : 1 < n) (h : ℕ) :
    ∃ c : Fin n → Vec (2*(h+1)), Function.Injective c ∧
      (∀ i, dot (c i) (c i) = 1) ∧ System c h := by
  let v := fun i : Fin n ↦ liftPoint (h+1) i.val
  have single (i : Fin n) : ∃ q, Top v q {i} := by
    simpa only [alone,union_empty] using
      (cut i.val 1 (∅ : Probe n) (by simp : (∅ : Probe n).card ≤ h))
  obtain ⟨c,norm,move⟩ := project_order hn v (normal (h+1))
    (fun i ↦ lift_norm _ _) (fun i ↦ normal_dot _ _) single
  refine ⟨c,?_,norm,?_⟩
  · intro i j eq
    by_contra ne
    obtain ⟨q,_,route⟩ := move {i} (singleton_nonempty _) (by simpa) (single i)
    have lt := route i (mem_singleton_self _) j (by simpa using (Ne.symm ne))
    rw [eq] at lt
    exact lt_irrefl _ lt
  intro a l T size pos room small
  have card := seg_count room
  refine move _ ((card_pos.mp (card.symm ▸ pos : 0 < (seg n a l).card)).mono
    subset_union_left) ?_ (cut a l T size)
  exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card.le size)) small

theorem negate {c : Fin n → Vec d} {T : Probe n} (ok : Route c T) :
    Route c Tᶜ := by
  obtain ⟨q,norm,top⟩ := ok
  refine ⟨(-1 : ℝ) • q, by rw [mul_left,mul_right,norm];norm_num,?_⟩
  intro i hi j hj
  have m : j ∈ T := by simpa using hj
  rw [mul_left,mul_left]
  simpa using top j m i (mem_compl.mp hi)

end Intervals
end LocalChoice
