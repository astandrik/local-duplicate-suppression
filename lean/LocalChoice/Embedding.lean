module

public import LocalChoice.Feature

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry Polynomial Match
variable {n m d r k s B : ℕ}

def join (a : ℝ) (v : Vec d) : Vec (d+1) := Fin.cons a v

theorem pair (x y : Vec d) (a b : ℝ) :
    dot (join a x) (join b y) = a*b + dot x y := by
  rw [join,join,dot,Fin.sum_univ_succ]
  simp [dot]

def stereo (r d : ℕ) (e z : ℝ) := (1 + radius r d e z)⁻¹ •
  join (1-radius r d e z) ((2:ℝ) • Y r d e z)

theorem denom (r d) (e z : ℝ) : 0 < 1 + radius r d e z := by
  have nonneg : 0 ≤ radius r d e z := by
    unfold radius dot
    exact sum_nonneg fun j _ ↦ mul_self_nonneg (Y r d e z j)
  linarith

theorem norm (r d) (e z : ℝ) : dot (stereo r d e z) (stereo r d e z) = 1 := by
  rw [stereo,mul_left,mul_right,pair,mul_left,mul_right]
  have h := denom r d e z
  change (1+radius r d e z)⁻¹*((1+radius r d e z)⁻¹ *
    ((1-radius r d e z)*(1-radius r d e z)+2*(2*radius r d e z))) = 1
  field_simp
  ring

def comparison (r d : ℕ) (e : ℝ) (P : ℝ[X]) (a z : ℝ) :=
  (P.eval z + a * radius r d e z) / (1+radius r d e z)

theorem realize (hr : 0<r) (rd : r≤d) {e : ℝ} (ne : e ≠ 0)
    (P : ℝ[X]) (deg : P.natDegree ≤ d) (a : ℝ) :
    ∃ (x : Vec (d+1)) (b : ℝ), ∀ z,
      dot x (stereo r d e z) + b = comparison r d e P a z := by
  let Q := adjust r P
  let u : Vec d := fun j ↦ Q.coeff (j.val+1)/(2*weight r (j.val+1) e)
  refine ⟨join ((Q.coeff 0-a)/2) u,(Q.coeff 0+a)/2,?_⟩
  intro z
  have v : dot u ((2:ℝ) • Y r d e z) + Q.coeff 0 = P.eval z := by
    rw [← coefficients hr rd P deg z]
    congr 1
    apply sum_congr rfl
    intro j _
    have nz : weight r (j.val+1) e ≠ 0 := by unfold weight;split <;> simp [ne]
    change Q.coeff (j.val+1)/(2*weight r (j.val+1) e) *
      (2*(weight r (j.val+1) e*plain r (j.val+1) z)) = Q.coeff _ * _
    field_simp
  rw [stereo,mul_right,pair,comparison,← v]
  have h := denom r d e z
  field_simp
  ring

def cloud (r d : ℕ) (e : ℝ) (p : Fin n → ℝ) := fun i ↦ stereo r d e (p i)

theorem route (hr : 0<r) (rd : r≤d) {e : ℝ} (ne : e ≠ 0)
    {T : Probe n} (live : T.Nonempty) (small : T.card<n) {p : Fin n → ℝ}
    {P : ℝ[X]} (deg : P.natDegree≤d) (a : ℝ)
    (sep : ∀ i ∈ T, ∀ j ∉ T,
      comparison r d e P a (p j) < comparison r d e P a (p i)) :
    Intervals.Route (cloud r d e p) T := by
  obtain ⟨u,b,eq⟩ := realize hr rd ne P deg a
  have top : Top (cloud r d e p) u T := by
    intro i hi j hj
    have h := sep i hi j hj
    rw [← eq,← eq] at h
    exact lt_of_add_lt_add_right h
  have nz : u ≠ 0 := by
    intro bad
    obtain ⟨i,m⟩ := live
    obtain ⟨j,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (univ : Probe n).card by rw [card_fin];exact small)
    have := top _ m _ out
    simp [bad] at this
  refine ⟨unit u,unit_norm nz,?_⟩
  intro i hi j hj
  simp only [unit,mul_left]
  exact mul_lt_mul_of_pos_left (top _ hi _ hj)
    (inv_pos.mpr (Real.sqrt_pos_of_pos (norm_pos nz)))

theorem ask (hr : 0<r) (rd : r≤d) {e : ℝ} (ne : e ≠ 0)
    {p : Fin n → ℝ} (inj : Function.Injective p) (T : Probe n)
    (live : T.Nonempty) (small : T.card<n) (few : 2*T.card ≤ d) :
    Intervals.Route (cloud r d e p) T := by
  have deg : (-Boundary.zeros p T).natDegree ≤ d := by
    rw [natDegree_neg,Boundary.degree];exact few
  apply route hr rd ne live small deg 0
  intro i hi j hj
  simp only [comparison,zero_mul,add_zero,eval_neg,Boundary.on hi,neg_zero,zero_div]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Boundary.off inj hj)) (denom _ _ _ _)

end Evaluation
end LocalChoice
