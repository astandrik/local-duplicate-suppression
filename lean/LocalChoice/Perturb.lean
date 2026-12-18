module

public import LocalChoice.Groups

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Geometry
open Filter Topology Polynomial
variable {r n t m p : ℕ}

def curve (t : ℕ) (s : Fin n → ℝ) (i : Fin n) := liftPoint t (s i)

theorem continuous_score (u : Vec (2*t+1)) :
    Continuous (fun z : ℝ ↦ dot u (liftPoint t z)) := by
  simp only [liftPoint,mul_right]
  refine Continuous.mul (Continuous.inv₀ ?_ (fun z ↦ (height_pos t z).ne')) ?_
  · unfold height
    fun_prop
  · unfold dot raw
    fun_prop

theorem open_routes {α : Type} [Finite α] (q : α → Vec (2*t+1)) (P : α → Probe n)
    (s : ℝ → Fin n → ℝ) (cont : ∀ i, Continuous (fun a ↦ s a i))
    (correct : ∀ x, Top (curve t (s 0)) (q x) (P x)) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ x, Top (curve t (s a)) (q x) (P x) := by
  unfold Top
  refine eventually_all.mpr fun x ↦ eventually_all.mpr fun i ↦ ?_
  by_cases mi : i ∈ P x
  · suffices h : ∀ᶠ a in 𝓝 (0:ℝ), ∀ j, j ∉ P x →
        dot (q x) (curve t (s a) j) < dot (q x) (curve t (s a) i) from
      h.mono (fun _ prop _ ↦ prop)
    apply eventually_all.mpr
    intro j
    by_cases mj : j ∈ P x
    · exact Eventually.of_forall (fun _ out ↦ (out mj).elim)
    have l := ((continuous_score (q x)).comp (cont j)).tendsto 0
    have h := ((continuous_score (q x)).comp (cont i)).tendsto 0
    exact (l.eventually_lt h (correct x i mi j mj)).mono (fun _ lt _ ↦ lt)
  · exact Eventually.of_forall (fun _ mem ↦ (mi mem).elim)

/-- Avoid equal parameters without losing any of a finite list of strict inequalities. -/
def shiftAll (s : Fin n → ℝ) (a : ℝ) (i : Fin n) := s i + a * (i.val:ℝ)

theorem distinct_near (s : Fin n → ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Function.Injective (shiftAll s a) := by
  suffices h : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i j, shiftAll s a i = shiftAll s a j → i = j from
    h.mono (fun _ good _ _ ↦ good _ _)
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases same : s i = s j
  · filter_upwards [self_mem_nhdsWithin] with a ha
    intro eq
    have pos : 0 < a := ha
    simp only [shiftAll,same,add_right_inj] at eq
    have h := mul_left_cancel₀ pos.ne' eq
    exact Fin.ext (by exact_mod_cast h)
  · have cc : Continuous (fun a ↦ shiftAll s a i - shiftAll s a j) := by
      unfold shiftAll
      fun_prop
    have l := cc.tendsto 0
    have nzero : shiftAll s 0 i - shiftAll s 0 j ≠ 0 := by
      simpa [shiftAll] using sub_ne_zero.mpr same
    filter_upwards [(l.eventually_ne nzero).filter_mono nhdsWithin_le_nhds] with a h
    exact fun eq ↦ (h (sub_eq_zero.mpr eq)).elim

theorem negative_off {T : Probe n} {a : ℝ} (miss : ∀ j ∈ T, a ≠ (j.val:ℝ)) :
    (separator T).eval a < 0 := by
  rw [separator,eval_neg,eval_prod,neg_lt_zero]
  refine prod_pos fun j hj ↦ ?_
  rw [eval_pow,eval_sub,eval_X,eval_C]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (miss j hj))

theorem strict_single (ht : 0<t) {s : Fin n → ℝ} (inj : Function.Injective s)
    (i : Fin n) : ∃ q, Top (curve t s) q {i} := by
  let P := -((X - C (s i))^2 : ℝ[X])
  have degree : P.natDegree ≤ 2*t := by
    simp only [P,natDegree_neg,natDegree_pow,natDegree_X_sub_C]
    omega
  refine ⟨functional t P,?_⟩
  intro k hk j hj
  have eq := mem_singleton.mp hk
  subst k
  have ne := inj.ne (show j ≠ i by simpa using hj)
  unfold curve
  rw [at_point _ degree,at_point _ degree]
  have z : P.eval (s i) = 0 := by simp [P]
  have neg : P.eval (s j) < 0 := by
    rw [show P = -((X - C (s i))^2 : ℝ[X]) from rfl,eval_neg,eval_pow,eval_sub,eval_X,
      eval_C,neg_lt_zero]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  rw [z,mul_zero]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (height_pos _ _)) neg

end Geometry
end LocalChoice
