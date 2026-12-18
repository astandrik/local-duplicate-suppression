module

public import LocalChoice.Planes

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

open Intervals

def Window (e : Slot n t ≃ Fin n) (s : ℕ) (b : Fin t → ℕ) : Probe n :=
  (univ.sigma (fun j ↦ seg (sides n j) (b j) (quota s j))).map e.toEmbedding

def Inside (n s : ℕ) (b : Fin t → ℕ) := ∀ j, b j + quota s j ≤ sides n j

theorem window_mem (e : Slot n t ≃ Fin n) (b : Fin t → ℕ) (x : Slot n t) :
    e x ∈ Window e s b ↔ b x.1 ≤ x.2.val ∧ x.2.val < b x.1 + quota s x.1 := by
  simp [Window]

theorem window_size (e : Slot n t ≃ Fin n) (ht : 0<t) {b : Fin t → ℕ}
    (room : Inside n s b) : (Window e s b).card = s := by
  rw [Window,card_map,card_sigma]
  simp only [seg_count (room _)]
  exact quota_sum ht s

/-- A two-sided gap from a common threshold. -/
def Gap (c : Fin n → Vec d) (g : ℝ) (x : Vec d) (C : Probe n) : Prop :=
  ∃ z : ℝ, (∀ i ∈ C, z + g ≤ dot x (c i)) ∧ (∀ i ∉ C, dot x (c i) ≤ z-g)

theorem Gap.strict {c : Fin n → Vec d} {g : ℝ} {x : Vec d} {C : Probe n}
    (h : Gap c g x C) (pos : 0 < g) : Top c x C := by
  obtain ⟨z,up,down⟩ := h
  intro i hi j hj
  linarith [up i hi,down j hj]

theorem Gap.flip {c : Fin n → Vec d} {g : ℝ} {x : Vec d} {C : Probe n}
    (h : Gap c g x C) : Gap c g ((-1:ℝ) • x) Cᶜ := by
  obtain ⟨z,up,down⟩ := h
  refine ⟨-z,?_,?_⟩
  · intro i hi
    rw [mul_left]
    linarith [down i (mem_compl.mp hi)]
  intro i hi
  rw [mul_left]
  linarith [up i (by simpa using hi)]

theorem window_gap (e : Slot n t ≃ Fin n) (ht : 0<t) (ts : t ≤ s) (sn : 2*s ≤ n)
    {b : Fin t → ℕ} (room : Inside n s b) :
    Gap (book e) (margin n t) (aim n s b) (Window e s b) := by
  have sp := (inv_pos.mpr (scale_pos ht ts sn)).le
  let z := (scale n s t)⁻¹
  have calcWeight (j : Fin t) : z * (weight n s j *
      threshold (sides n j) (quota s j)) = z := by rw [threshold_cancel ts sn,mul_one]
  refine ⟨z,?_,?_⟩
  · intro i hi
    obtain ⟨⟨j,k⟩,rfl⟩ := e.surjective i
    obtain ⟨u,v⟩ := (window_mem e b _).mp hi
    have on := (cutoff (qpos ts j) (half sn j)).2.2.1.trans
      (arc_inside (qpos ts j) (half sn j) u v)
    have bound := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left on (weight_pos ts sn j).le) sp
    rw [mul_add,mul_add,calcWeight] at bound
    rw [at_slot]
    exact (add_le_add le_rfl (margin_le ts sn j)).trans bound
  intro i hi
  obtain ⟨⟨j,k⟩,rfl⟩ := e.surjective i
  have off := (arc_outside (qpos ts j) (room j) k.isLt
    (mt (window_mem e b ⟨j,k⟩).mpr hi)).trans (cutoff (qpos ts j) (half sn j)).2.2.2
  have bound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left off (weight_pos ts sn j).le) sp
  rw [mul_sub,mul_sub,calcWeight] at bound
  rw [at_slot]
  exact bound.trans (sub_le_sub_left (margin_le ts sn j) z)

end Regular
end LocalChoice
