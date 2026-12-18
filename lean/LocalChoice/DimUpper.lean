module

public import LocalChoice.Patterns

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Shallow
open Geometry
variable {n d r : ℕ}

def scores (c : Fin n → Vec d) (W : Probe n) : Vec d →ₗ[ℝ] (↥W → ℝ) where
  toFun x i := dot x (c i)
  map_add' x y := by ext i; simp [dot,add_mul,sum_add_distrib]
  map_smul' a x := by ext i; simp

theorem trace_bound (c : Fin n → Vec d) (r : ℕ) (W : Probe n) (hw : W.Nonempty) :
    (tracesAt (possible c r) W).card ≤ signCost r d * W.card^min r (d/2) := by
  let V := (scores c W).range
  let cut (T : Probe n) := Finset.subtype (fun i ↦ i ∈ W) T
  let F := (tracesAt (possible c r) W).image cut
  have rank : Module.finrank ℝ V ≤ d := by
    simpa [Vec, Module.finrank_pi] using (LinearMap.finrank_range_le (scores c W))
  have restore (T) (hT : T ∈ tracesAt (possible c r) W) :
      (cut T).image Subtype.val = T := by
    obtain ⟨C,_,rfl⟩ := mem_image.mp hT
    ext i
    constructor
    · rintro h
      obtain ⟨j,m,rfl⟩ := mem_image.mp h
      exact mem_subtype.mp m
    · intro mi
      exact mem_image.mpr ⟨⟨i,(mem_inter.mp mi).2⟩,mem_subtype.mpr mi,rfl⟩
  have eq : F.card = (tracesAt (possible c r) W).card := by
    refine card_image_of_injOn ?_
    intro T ht U hu same
    exact (restore T ht).symm.trans
      ((congrArg (Finset.image Subtype.val) same).trans (restore U hu))
  have prop (T) (ht : T ∈ F) : T.card ≤ r ∧ Above V T := by
    obtain ⟨U,hit,rfl⟩ := mem_image.mp ht
    obtain ⟨C,mC,rfl⟩ := mem_image.mp hit
    obtain ⟨hc,x,top⟩ := mem_filter.mp mC
    have size := mem_placements.mp hc
    constructor
    · unfold cut
      rw [card_subtype]
      exact (card_filter_le _ _).trans ((card_le_card inter_subset_left).trans size.le)
    refine ⟨⟨scores c W x, x, rfl⟩,?_⟩
    intro i hi j hj
    have ci := (mem_inter.mp (mem_subtype.mp hi)).1
    exact top i ci j (fun m ↦ hj (mem_subtype.mpr (mem_inter.mpr ⟨m,j.property⟩)))
  rw [← eq,← Fintype.card_coe W]
  apply patterns (by rw [Fintype.card_coe]; exact card_pos.mpr hw) V rank F
  · exact fun _ ht ↦ (prop _ ht).1
  · exact fun _ ht ↦ (prop _ ht).2

end Shallow

namespace Geometry
open Shallow
variable {n d r : ℕ}

def cost (r d : ℕ) := r * signCost r d

/-- The same local scheme handles every probe size simultaneously. -/
theorem dimension_upper (hd : 2 ≤ d) (hr : 0 < r) (hn : 0 < n)
    (c : Fin n → Vec d) :
    vectorWorks c r (cost r d * n^(min r (d/2)-1)) (fun _ ↦ True) := by
  have pos : 0 < min r (d/2) := by omega
  apply upper_from_trace
  · unfold cost signCost
    positivity
  intro W hw
  apply (Nat.mul_le_mul_left r (trace_bound c r W hw)).trans
  have le : W.card ≤ n := by simpa using card_le_univ W
  rw [← Nat.sub_add_cancel pos, pow_succ]
  rw [Nat.add_sub_cancel]
  calc
    _ ≤ r * (signCost r d * (n ^ (min r (d/2)-1) * W.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)))
    _ = _ := by unfold cost; ring

end Geometry
end LocalChoice
