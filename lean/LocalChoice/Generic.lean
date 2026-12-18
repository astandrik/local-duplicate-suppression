module

public import LocalChoice.TraceCode
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace LocalChoice.Shallow

/-- Avoid finitely many proper subspaces while preserving a condition open along lines. -/
theorem avoid_subspaces {E J : Type} [AddCommGroup E] [Module ℝ E] [Finite J]
    (A : J → Submodule ℝ E) (proper : ∀ j, (A j) ≠ ⊤)
    (P : E → Prop) (seed : ∃ x, P x)
    (stable : ∀ x, P x → ∀ y : E, ∀ᶠ a in 𝓝 (0:ℝ), P (x + a • y)) :
    ∃ x, P x ∧ ∀ j, x ∉ A j := by
  let _ := Fintype.ofFinite J
  have aux (T : Finset J) : ∃ x, P x ∧ ∀ j ∈ T, x ∉ A j := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := seed
      exact ⟨x,hx,by simp⟩
    | @insert j T _ ih =>
      obtain ⟨x,hx,old⟩ := ih
      by_cases seen : x ∈ A j
      · obtain ⟨y,hy⟩ : ∃ y : E, y ∉ A j := by
          by_contra! full
          exact proper j (top_unique (fun y _ ↦ full y))
        have cont : ∀ᶠ a in 𝓝 (0:ℝ), ∀ k, k ∈ T → x+a • y ∉ A k := by
          refine eventually_all.mpr fun k ↦ ?_
          by_cases inT : k ∈ T
          · obtain ⟨ψ,nz,sub⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
              (old k inT) (by infer_instance)
            have h : Continuous (fun a : ℝ ↦ ψ x + a*ψ y) := by fun_prop
            filter_upwards [(h.continuousAt (x := 0)).eventually_ne (by simpa using nz)]
              with a avoid
            intro _ bad
            have zero : ψ (x+a • y) = 0 := by
              have m : ψ (x + a • y) ∈ (A k).map ψ := Submodule.mem_map_of_mem bad
              rw [sub] at m
              exact m
            exact avoid (by simpa using zero)
          exact Eventually.of_forall fun _ m ↦ (inT m).elim
        obtain ⟨a,positive,px,none⟩ := (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0<a ∧ P (x+a • y) ∧
            ∀ k, k ∈ T → x+a • y ∉ A k from
          (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0<a from self_mem_nhdsWithin).and
            (((stable x hx y).and cont).filter_mono nhdsWithin_le_nhds)).exists
        refine ⟨x+a • y,px,?_⟩
        intro k m
        rcases mem_insert.mp m with rfl|m
        · intro hit
          have z : a • y ∈ A k := by simpa using (A k).sub_mem hit seen
          exact hy (by simpa [smul_smul, positive.ne'] using (A k).smul_mem a⁻¹ z)
        · exact none k m
      · refine ⟨x,hx,?_⟩
        intro k m
        rcases mem_insert.mp m with e|m
        · exact e.symm ▸ seen
        · exact old k m
  obtain ⟨x,hx,h⟩ := aux univ
  exact ⟨x,hx,fun j ↦ h j (mem_univ _)⟩

end LocalChoice.Shallow
