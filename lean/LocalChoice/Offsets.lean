module

public import LocalChoice.Generic

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

open Filter Topology
namespace Shallow
variable {I : Type} [Fintype I] {d r : ℕ}

abbrev Space (I : Type) := Submodule ℝ (I → ℝ)

def Strict (b x : I → ℝ) (T : Finset I) : Prop :=
  ∀ i, (i ∈ T → b i < x i) ∧ (i ∉ T → x i < b i)

def Weak (b x : I → ℝ) (T : Finset I) : Prop :=
  ∀ i, (i ∈ T → b i ≤ x i) ∧ (i ∉ T → x i ≤ b i)

def tight (b x : I → ℝ) := univ.filter fun i ↦ x i = b i

@[simp] theorem mem_tight {b x : I → ℝ} {i : I} :
    i ∈ tight b x ↔ x i = b i := by simp [tight]

def restrict (T : Finset I) : (I → ℝ) →ₗ[ℝ] (↥T → ℝ) :=
  LinearMap.pi fun j ↦ LinearMap.proj j.val

def project (V : Space I) (T : Finset I) := (restrict T).comp V.subtype

def flat (V : Space I) (T : Finset I) : Space I :=
  (LinearMap.range (project V T)).comap (restrict T)

theorem flat_proper (V : Space I) (rank : Module.finrank ℝ V ≤ d)
    (T : Finset I) (big : d < T.card) : flat V T ≠ ⊤ := by
  intro eq
  have surj : Function.Surjective (project V T) := by
    intro y
    let b : I → ℝ := fun i ↦ if h : i ∈ T then y ⟨i,h⟩ else 0
    have m : b ∈ flat V T := eq.symm ▸ Submodule.mem_top
    obtain ⟨v,hv⟩ : ∃ v, project V T v = restrict T b := m
    refine ⟨v,hv.trans ?_⟩
    funext i
    change b i = y i
    simp [b,i.property]
  have dim := (LinearMap.finrank_le_finrank_of_surjective surj).trans rank
  rw [Module.finrank_pi,Fintype.card_coe] at dim
  omega

/-- Perturb offsets, preserving every strict sign pattern that we wish to count.
At most d hyperplanes then meet at any one score vector. -/
theorem offset_choice (V : Space I) (rank : Module.finrank ℝ V ≤ d)
    (F : Finset (Finset I)) (a : I → ℝ)
    (e : ∀ T : ↥F, ∃ x : ↥V, Strict a x.val T.val) :
    ∃ b : I → ℝ, (∀ T : ↥F, ∃ x : ↥V, Strict b x.val T.val) ∧
      ∀ x : ↥V, (tight b x).card ≤ d := by
  choose X hx using e
  let J := {T : Finset I // d < T.card}
  let P := fun b : I → ℝ ↦ ∀ T : ↥F, Strict b (X T).val T.val
  have stable (u) (hu : P u) (v : I → ℝ) :
      ∀ᶠ ε in 𝓝 (0:ℝ), P (u+ε • v) := by
    refine eventually_all.mpr fun T ↦ eventually_all.mpr fun i ↦ ?_
    have cont : Continuous (fun ε : ℝ ↦ (u+ε • v) i) := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    by_cases hi : i ∈ T.val
    · have lt := (hu T i).1 hi
      have near := (cont.tendsto 0).eventually (eventually_lt_nhds
        (show (u+(0:ℝ) • v) i < (X T).val i by simpa using lt))
      exact near.mono fun _ h ↦ ⟨fun _ ↦ h,fun n ↦ (n hi).elim⟩
    · have lt := (hu T i).2 hi
      have near := (cont.tendsto 0).eventually (eventually_gt_nhds
        (show (X T).val i < (u+(0:ℝ) • v) i by simpa using lt))
      exact near.mono fun _ h ↦ ⟨fun m ↦ (hi m).elim,fun _ ↦ h⟩
  obtain ⟨b,all,avoid⟩ := avoid_subspaces (fun T : J ↦ flat V T.val)
    (fun T ↦ flat_proper V rank _ T.property) P ⟨a,hx⟩ stable
  refine ⟨b,fun T ↦ ⟨_,all T⟩,?_⟩
  intro x
  by_contra! many
  let T : J := ⟨tight b x,many⟩
  apply avoid T
  show restrict T.val b ∈ LinearMap.range (project V T.val)
  refine ⟨x,?_⟩
  funext i
  change x.val i.val = b i.val
  exact mem_tight.mp i.property

end Shallow
end LocalChoice
