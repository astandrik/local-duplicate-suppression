module

public import LocalChoice.EvalRecovery
public import LocalChoice.Ends

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry
variable {n k r m d B : ℕ}

open Squares Refined
variable {F : Finset (Probe n)} {U : Probe n} {l : ℕ}
  {p b h t M : ℕ}

theorem slack (hp : 2 ≤ p) (pr : p<r) (small : p=2 ∨ p=3 ∨ p=4) :
    exponent r p + 1 < r := by
  have pos : 1 ≤ extremal r p := by
    rcases small with rfl|sm
    · have w := Pair.pair_exp (by omega : 0 < r)
      unfold exponent at w
      omega
    refine le_trans ?_ (Cyclic.lower_extremal (by omega) sm)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  unfold exponent
  omega

theorem cancel (lv : Design r l U F) (hn : 0<n) (space : h+1 ≤ l)
    (bound : F.card ≤ M * (n * (B * (k^t * ((d*m)^(h-t) * n^(l-1-h)))))) :
    n^h ≤ ((volume r l)^l * M * k^t * d^(h-t)) * m^(h-t) * B := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn (l-h))
  calc
    n^h * n^(l-h) = n^l := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    _ ≤ _ := lv.many
    _ ≤ _ := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [show l-h = l-1-h+1 by omega,pow_succ,mul_pow];ring

theorem expanded (hr : 0<r) (hn : 4 ≤ n) (hb : 0<b) (le : b ≤ 2*n^r)
    (f : Code n b) (χ : Painting n r) (i : Fin n) (y : Fin b) :
    (enlarged f χ i y).card ≤ price r * width n := by
  have low : 2*b ≤ n^(r+1) := by
    rw [pow_succ']
    apply le_trans (Nat.mul_le_mul_left 2 le)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hn
  have high : n^(r+1) < 2^((r+1)*growth n) := by
    rw [mul_comm (r+1),pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by omega)
  have old := (Nat.log_lt_of_lt_pow (by omega : 2*b ≠ 0) (low.trans_lt high)).le
  have bd : Walk.budget (2*b) ≤ 8 * ((r+1)*width n) := by
    have h : growth n ≤ width n * width n := Nat.lt_succ_sqrt _
    have gt : r+1 < (r+1) * (r+1) := by nlinarith
    have w : 0 < width n := Nat.succ_pos _
    unfold Walk.budget
    apply Nat.mul_le_mul_left
    apply Nat.sqrt_lt.mpr
    calc
      _ ≤ (r+1)*(width n*width n) := old.trans (Nat.mul_le_mul_left _ h)
      _ < ((r+1)*(r+1))*(width n*width n) :=
        Nat.mul_lt_mul_of_pos_right gt (Nat.mul_pos w w)
      _ = _ := by ring
  apply le_trans (enlarged_size f χ i y)
  have a : secondBound r ≤ secondBound r * width n :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine (Nat.add_le_add a (Nat.mul_le_mul_left (cells r) (Nat.mul_le_mul_left 2 bd))).trans ?_
  refine le_trans (le_of_eq ?_)
    (Nat.mul_le_mul_right (width n)
      (Nat.le_succ (secondBound r + cells r * (2 * (8 * (r+1))))))
  ring


end Evaluation
end LocalChoice
