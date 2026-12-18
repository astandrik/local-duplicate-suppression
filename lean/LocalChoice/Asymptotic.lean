module

public import LocalChoice.Literal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace LocalChoice.Paper

/-- Totalized outside the range with a feasible alphabet. -/
def optimum (n r : ℕ) (legal : ℕ → Prop) : ℕ :=
  if a : ∃ B, works n r B legal then Nat.find a else 0

def scale (n : ℕ) : ℝ := Real.log n

theorem scale_top : Tendsto scale atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem scale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < scale n := by
  apply Real.log_pos
  exact_mod_cast (show 1 < n by omega)

theorem log_loss_bound {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * scale n := by
  have length : (2:ℝ)^(Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have a := Real.log_le_log (by positivity) length
  rw [Real.log_pow] at a
  have b : Real.log 2 ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  unfold scale
  push_cast
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ p]
  linarith

theorem log_loss_small :
    Tendsto (fun n : ℕ ↦ Real.log ((Nat.log 2 n + 1 : ℕ) : ℝ) / scale n) atTop (𝓝 0) := by
  have small : Tendsto (fun n : ℕ ↦ Real.log (scale n) / scale n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp scale_top
  have cap := (scale_top.const_div_atTop (Real.log (2/Real.log 2))).add small
  rw [zero_add] at cap
  refine squeeze_zero' ?_ ?_ cap
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (Real.log_natCast_nonneg _) (scale_pos hn).le
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p := scale_pos hn
  have a := Real.log_le_log (by positivity) (log_loss_bound hn)
  have q : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_mul (by positivity) p.ne'] at a
  rw [← add_div]
  exact div_le_div_of_nonneg_right a p.le

theorem minimum_bound {n r p c : ℕ} {legal : ℕ → Prop} {loss : ℕ → ℕ}
    (hn : 2*r < n)
    (sand : (∃ B, works n r B legal ∧ B ≤ r*n^(r-1-maxOut r p)) ∧
      ∀ B, works n r B legal →
        n^(r-1-maxOut r p) ≤ c * loss n ^ (r-1-maxOut r p) * B) :
    0 < optimum n r legal ∧ optimum n r legal ≤ r*n^(r-1-maxOut r p) ∧
      n^(r-1-maxOut r p) ≤ c * loss n ^ (r-1-maxOut r p) * optimum n r legal := by
  obtain ⟨⟨B,w,hB⟩,lower⟩ := sand
  have ok : ∃ a, works n r a legal := ⟨B,w⟩
  unfold optimum
  rw [dite_eq_left ok]
  have opt := Nat.find_spec ok
  exact ⟨((works_iff (by omega) legal).mp opt).1,(Nat.find_min' ok w).trans hB,lower _ opt⟩

theorem sandwich_limit (r p : ℕ) (hr : 0 < r) (legal : ℕ → Prop) (loss : ℕ → ℕ)
    (sand : sandwich r p legal loss) (pos : ∀ n, 0 < loss n)
    (low : Tendsto (fun n : ℕ ↦ Real.log (loss n) / scale n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.log (optimum n r legal) / Real.log n) atTop
      (𝓝 ((r-1-maxOut r p : ℕ) : ℝ)) := by
  let h := r-1-maxOut r p
  obtain ⟨c,hc,body⟩ := sand
  have upper := (scale_top.const_div_atTop (Real.log r)).add
    (tendsto_const_nhds (x := (h:ℝ)) (f := atTop))
  have lower := (tendsto_const_nhds (x := (h:ℝ)) (f := (atTop : Filter ℕ))).sub
    ((scale_top.const_div_atTop (Real.log c)).add (low.const_mul (h:ℝ)))
  rw [mul_zero,add_zero,sub_zero] at lower
  rw [zero_add] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (2*r)] with n hn
    obtain ⟨hpos,_,hl⟩ := minimum_bound (p := p) (loss := loss) (c := c) hn (body n hn)
    have posn := scale_pos (show 2 ≤ n by omega)
    have pl := pos n
    have pn : 0 < n := by omega
    have est : (n:ℝ)^h ≤ (c:ℝ)*(loss n:ℝ)^h*optimum n r legal := by
      exact_mod_cast hl
    have a := Real.log_le_log (by positivity) est
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow] at a
    unfold scale at *
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (2*r)] with n hn
    obtain ⟨hpos,hu,_⟩ := minimum_bound (p := p) (loss := loss) (c := c) hn (body n hn)
    have posn := scale_pos (show 2 ≤ n by omega)
    have pn : 0 < n := by omega
    have est : (optimum n r legal:ℝ) ≤ (r:ℝ)*(n:ℝ)^h := by exact_mod_cast hu
    have a := Real.log_le_log (by positivity) est
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at a
    unfold scale at *
    field_simp
    linarith

theorem triples_limit (r : ℕ) (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ ↦ Real.log (optimum n r (fun m ↦ m = 3)) / Real.log n)
      atTop (𝓝 ((r-1-maxOut r 3 : ℕ) : ℝ)) := by
  apply sandwich_limit r 3 (by omega) _ (fun _ ↦ 1) (triples r hr) (by simp)
  simp

theorem quadruples_limit (r : ℕ) (hr : 4 ≤ r) :
    Tendsto (fun n : ℕ ↦ Real.log (optimum n r (fun m ↦ m ≤ 4)) / Real.log n)
      atTop (𝓝 ((r-1-maxOut r 4 : ℕ) : ℝ)) :=
  sandwich_limit r 4 (by omega) _ _ (quadruples r hr) (by intro; omega) log_loss_small

end LocalChoice.Paper
