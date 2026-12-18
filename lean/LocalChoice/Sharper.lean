module

public import LocalChoice.TwoCount
public import LocalChoice.Literal

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Refined

variable {n r B : ℕ} {f : Code n B}

theorem packing (hr : 0 < r) (hn : 2*r < n) (hb : 0 < B)
    (hf : Correct f r (fun k ↦ k ≤ 4)) (small : B < n ^ exponent r 4) :
    let h := exponent r 4
    let t := min 2 h
    n.choose r ≤ colorCost r *
      (n * (B * (secondBound r ^ t * ((price r * width n) ^ (h-t) * n ^ (r-1-h))))) := by
  let h := exponent r 4
  let t := min 2 h
  rw [← placements_card]
  apply average_count _ (fun C χ ↦ Good f r C χ)
  · exact fun _ hc ↦ good_many f (mem_placements.mp hc)
  intro χ
  apply pair_count f (secondLists f r) (enlarged f χ) (second_size f r)
    (size f χ hr hn hb small)
  intro C m
  obtain ⟨mc,good⟩ := mem_filter.mp m
  have hc := mem_placements.mp mc
  obtain ⟨i,hi,big⟩ := usable_witness hr hf hn hc good
  let U := second f r C i
  let V := enlarged f χ i (f.label C i)
  have inc : U ⊆ V := subset_union_left
  have minU : t ≤ ((U ∩ C).erase i).card := by
    unfold usable at big
    split at big
    · rename_i he
      exact (min_le_left 2 h).trans he
    · exact (min_le_right 2 h).trans big
  have minV : h ≤ ((V ∩ C).erase i).card := by
    unfold usable at big
    split at big
    · exact big
    · refine big.trans (card_le_card ?_)
      intro j hj
      obtain ⟨ne,mj⟩ := mem_erase.mp hj
      obtain ⟨ju,jc⟩ := mem_inter.mp mj
      exact mem_erase.mpr ⟨ne,mem_inter.mpr ⟨inc ju,jc⟩⟩
  exact ⟨i,hi,two_mem hc hi (min_le_right 2 h) inc minU minV⟩

def constant (r : ℕ) : ℕ :=
  let h := exponent r 4
  2^r * r.factorial * colorCost r * secondBound r ^ min 2 h * price r ^ (h-2) + 1

theorem lower (hr : 0 < r) (hn : 2*r < n) (hb : 0 < B)
    (hf : Correct f r (fun k ↦ k ≤ 4)) :
    n ^ exponent r 4 ≤ constant r * width n ^ (exponent r 4 - 2) * B := by
  let h := exponent r 4
  let k := secondBound r
  let t := min 2 h
  by_cases small : B < n^h
  · have bound := packing hr hn hb hf small
    have basic : n^r ≤ 2^r * r.factorial * n.choose r := by
      calc
        n^r ≤ (2 * (n+1-r))^r := Nat.pow_le_pow_left (by omega) _
        _ = 2^r * (n+1-r)^r := mul_pow _ _ _
        _ ≤ 2^r * n.descFactorial r :=
          Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n r)
        _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    have hh : h < r := exponent_lt hr _
    have e : h - t = h - 2 := by unfold t; omega
    have free : (2^r * r.factorial * colorCost r * k^t * price r^(h-2)) ≤ constant r :=
      Nat.le_succ _
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) (r-h))
    change n^h * n^(r-h) ≤ constant r * width n^(h-2)*B*n^(r-h)
    calc
      _ = n^r := by rw [← pow_add,Nat.add_sub_of_le hh.le]
      _ ≤ _ := basic
      _ ≤ _ := Nat.mul_le_mul_left _ bound
      _ = (2^r * r.factorial * colorCost r * k^t * price r^(h-2)) *
          width n^(h-2)*B*n^(r-h) := by
        change 2^r * r.factorial *
          (colorCost r * (n * (B * (k^t * ((price r * width n)^(h-t)*n^(r-1-h)))))) = _
        rw [e,show r-h = r-1-h+1 by omega, pow_succ, mul_pow]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ free))
  · apply le_trans (Nat.le_of_not_lt small)
    apply Nat.le_mul_of_pos_left
    unfold constant width
    positivity

end Refined

/-- Sharpened four-probe theorem with the original, unrestricted Boolean decoder. -/
theorem Paper.quadruples_sharp (r : ℕ) (hr : 4 ≤ r) :
    let h := r - 1 - Paper.maxOut r 4
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 2*r < n →
      (∃ B, Paper.works n r B (fun k ↦ k ≤ 4) ∧ B ≤ r*n^h) ∧
      ∀ B, Paper.works n r B (fun k ↦ k ≤ 4) →
        n^h ≤ c * ((Nat.log 2 n).sqrt+1)^(h-2)*B := by
  rw [Paper.maxOut_eq r (.inr rfl)]
  refine ⟨Refined.constant r, Nat.succ_pos _, fun n hn ↦ ?_⟩
  have pos : 0 < n := by omega
  have hp : 0 < r := by omega
  simp only [Paper.works_iff pos]
  refine ⟨upper hp (by decide) pos (fun _ e ↦ e), ?_⟩
  rintro B ⟨hb,f,hf⟩
  exact Refined.lower hp hn hb hf

end LocalChoice
