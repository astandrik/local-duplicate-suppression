module

public import LocalChoice.Cycle

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Squares

def growth (n : ℕ) := Nat.log 2 n + 1
def chargeCost (r : ℕ) :=
  secondBound r + secondBound r * ((r+1)*(r+1)*(2*r)) + 1

def prefactor (r : ℕ) :=
  2^r * r.factorial * colorCost r * chargeCost r ^ exponent r 4

variable {n r B : ℕ} {f : Code n B}

theorem log_bound (hr : 0 < r) (hn : 2*r < n) (hb : 0 < B)
    (small : B < n ^ exponent r 4) : Nat.log 2 (2 * B) ≤ r * growth n := by
  have pos : 0 < n := by omega
  have a : 2*B ≤ n^r := by
    calc
      2*B ≤ n * n^exponent r 4 := Nat.mul_le_mul (by omega) small.le
      _ = n^(exponent r 4+1) := by ring
      _ ≤ n^r := Nat.pow_le_pow_right pos (exponent_lt hr 4)
  have b : n^r < 2^(r*growth n) := by
    rw [Nat.mul_comm r, pow_mul]
    have lt : n < 2^growth n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    exact Nat.pow_lt_pow_left lt hr.ne'
  exact (Nat.log_lt_of_lt_pow (by omega : 2*B ≠ 0) (a.trans_lt b)).le

theorem size_bound (hr : 0 < r) (hn : 2*r < n) (hb : 0 < B)
    (small : B < n ^ exponent r 4) (f : Code n B) (χ : Painting n r) (i : Fin n) (z : Fin B) :
    (large f χ i z).card ≤ chargeCost r * growth n := by
  apply le_trans (large_size f χ i z)
  let F := secondBound r
  let K := (r+1)*(r+1)
  calc
    _ ≤ F * growth n + F * (K * (2 * (r * growth n))) := by
      apply Nat.add_le_add
      · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      · exact Nat.mul_le_mul_left F (Nat.mul_le_mul_left K
          (Nat.mul_le_mul_left 2 (log_bound hr hn hb small)))
    _ = (F + F * (K * (2*r))) * growth n := by ring
    _ ≤ chargeCost r * growth n := Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem lower_four (hr : 0 < r) (hn : 2*r < n)
    (hb : 0 < B) (hf : Correct f r (fun k ↦ k ≤ 4)) :
    n ^ exponent r 4 ≤ prefactor r * growth n ^ exponent r 4 * B := by
  by_cases small : B < n^exponent r 4
  · unfold prefactor
    apply count_to_power hn (exponent_lt hr _)
    rw [← placements_card]
    apply average_count _ (fun C χ ↦ Good f r C χ)
    · exact fun _ hc ↦ good_many f (mem_placements.mp hc)
    intro χ
    apply count_lists f (large f χ) (size_bound hr hn hb small f χ)
    intro C hc
    obtain ⟨eq,g⟩ := mem_filter.mp hc
    have size := mem_placements.mp eq
    exact ⟨size,four_witness hr hf hn size g⟩
  · apply le_trans (Nat.le_of_not_lt small)
    apply Nat.le_mul_of_pos_left
    have fac := Nat.factorial_pos r
    unfold prefactor growth chargeCost colorCost
    positivity

end Squares

/-- All probes up to size four. No locality restriction beyond the symbol and the probe. -/
theorem four (r : ℕ) (hr : 4 ≤ r) : Four r := by
  have hr' : 0 < r := by omega
  refine ⟨Squares.prefactor r, ?_, ?_⟩
  · have fac := Nat.factorial_pos r
    unfold Squares.prefactor Squares.chargeCost colorCost
    positivity
  intro n hn
  refine ⟨upper hr' (by decide) (by omega) (fun _ e ↦ e), ?_⟩
  rintro B ⟨hb,f,hf⟩
  exact Squares.lower_four hr' hn hb hf

end LocalChoice
