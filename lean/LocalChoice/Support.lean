module

public import LocalChoice.Vertex

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Shallow
variable {I : Type} {d r : ℕ} {V : Space I} {b : I → ℝ} {T : Finset I}

/-- A common dual vector separates finitely many candidates. -/
theorem separate {J : Type} [Finite J] (X : J → ↥V) :
    ∃ f : Module.Dual ℝ ↥V, ∀ i j, f (X i) = f (X j) → X i = X j := by
  let K := {p : J × J // X p.1 ≠ X p.2}
  let E (k : K) := Module.Dual.eval ℝ ↥V (X k.val.1 - X k.val.2)
  have proper (k : K) : LinearMap.ker (E k) ≠ ⊤ := by
    intro e
    obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr k.property)
    have mem : g ∈ LinearMap.ker (E k) := e.symm ▸ Submodule.mem_top
    exact hg (LinearMap.mem_ker.mp mem)
  obtain ⟨f,_,h⟩ := avoid_subspaces (fun k ↦ LinearMap.ker (E k)) proper
    (fun _ ↦ True) ⟨0,trivial⟩ (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial)
  refine ⟨f,?_⟩
  intro i j he
  by_contra ne
  apply h ⟨(i,j),ne⟩
  show f (X i - X j) = 0
  rw [map_sub,he,sub_self]

theorem coefficients {A : Finset I} (inj : Function.Injective (project V A))
    (f : Module.Dual ℝ ↥V) :
    ∃ w : ↥A → ℝ, ∀ y : ↥V, f y = ∑ i : ↥A, y.val i * w i := by
  obtain ⟨L,id⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr inj)
  let F := f.comp L
  refine ⟨fun i ↦ F (Pi.single i 1),?_⟩
  intro y
  have step (i : ↥A) : y.val i * F (Pi.single i 1) =
      F (Pi.single i (project V A y i)) := by
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    by_cases h : j=i
    · subst j
      simp
      rfl
    simp [Pi.single_eq_of_ne h]
  simp only [step,← map_sum,univ_sum_single]
  have e : L (project V A y) = y := DFunLike.congr_fun id y
  simp [F,e]

def signed (p : Bool) (a : ℝ) := if p then a else -a

theorem small_sign {A : Finset I} (size : A.card ≤ d) (w : ↥A → ℝ) :
    ∃ p : Bool, (univ.filter fun i ↦ signed p (w i) < 0).card ≤ d / 2 := by
  have c := card_filter_add_card_filter_not (s := univ) (fun i ↦ w i < 0)
  rw [card_univ,Fintype.card_coe] at c
  by_cases h : (univ.filter fun i ↦ w i < 0).card ≤ d / 2
  · exact ⟨true,h⟩
  refine ⟨false,(card_le_card ?_).trans
    (show (univ.filter fun i ↦ ¬ w i < 0).card ≤ d / 2 by omega)⟩
  intro i hi
  have hn : -w i < 0 := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,by linarith⟩

theorem support {A : Finset I} (inj : Function.Injective (project V A))
    (size : A.card ≤ d) (f : Module.Dual ℝ ↥V) :
    ∃ (p : Bool) (E : Finset I), E ⊆ A ∧ E.card ≤ d / 2 ∧
      ∀ x y : ↥V, (∀ i ∈ A, y.val i ≤ x.val i) → (∀ i ∈ E, y.val i = x.val i) →
        signed p (f y) ≤ signed p (f x) := by
  obtain ⟨w,expansion⟩ := coefficients inj f
  obtain ⟨p,bound⟩ := small_sign size w
  let N := univ.filter fun i ↦ signed p (w i) < 0
  refine ⟨p,N.image Subtype.val,?_,card_image_le.trans bound,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  intro x y le eq
  have form (z : ↥V) : signed p (f z) = ∑ i : ↥A, z.val i * signed p (w i) := by
    rw [expansion]
    cases p <;> simp [signed,sum_neg_distrib]
  rw [form,form]
  apply sum_le_sum
  intro j _
  by_cases hj : signed p (w j) < 0
  · rw [eq _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)]
  exact mul_le_mul_of_nonneg_right (le _ j.property) (le_of_not_gt hj)

end Shallow
end LocalChoice
