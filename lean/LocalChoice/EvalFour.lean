module

public import LocalChoice.EvalFew

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry
variable {n k r m d B : ℕ}

open Squares Refined
variable {F : Finset (Probe n)} {U : Probe n} {l : ℕ} {p b : ℕ}

theorem pack_four (lv : Design r l U F) (hn : 2*r < n) (pr : 4<r)
    (lr : l≤r) (room : exponent r 4+1 ≤ l)
    (lab : Probe n → Fin n → Fin B) (f : Code n b) (enc : Fin B → Fin b)
    (low : b ≤ 2*n^r) (hf : Correct f r (fun k ↦ k ≤ 4))
    (align : ∀ T ∈ F, ∀ i, f.label T i = enc (lab T i)) :
    let h := exponent r 4
    let t := min 2 h
    F.card ≤ colorCost r *
      (n * (B * (secondBound r ^ t * ((price r * width n) ^ (h-t) * n ^ (l-1-h))))) := by
  let h := exponent r 4
  let t := min 2 h
  have hr : 0<r := by omega
  have hb : 0 < b :=
    lt_of_le_of_lt (Nat.zero_le _) (f.label ∅ ⟨0,by omega⟩).isLt
  -- Average only over the evaluation code. Other placements use fallback labels.
  apply average_count F (fun C χ ↦ Good f r C χ)
  · exact fun C hc ↦ good_many f (lv.size C hc)
  intro χ
  apply restricted_count lv (filter_subset _ _) lr room (min_le_right _ _) lab
    (fun i y ↦ secondLists f r i (enc y)) (fun i y ↦ enlarged f χ i (enc y))
    (fun i _ ↦ second_size f r i _) (fun i _ ↦ expanded hr (by omega) hb low f χ i _)
  intro C m
  obtain ⟨mc,good⟩ := mem_filter.mp m
  have hc := lv.size C mc
  obtain ⟨i,hi,big⟩ := usable_witness hr hf (by omega) hc good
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
  refine ⟨i,hi,?_⟩
  rw [← align C mc i]
  exact two_mem hc hi (min_le_right 2 h) inc minU minV

def factor4 (r l : ℕ) :=
  let h := exponent r 4
  (volume r l)^l * colorCost r * secondBound r ^ min 2 h * price r^(h-2) + 1

theorem four (lv : Design r l U F) (hn : 2*r < n) (pr : 4<r)
    (lr : l≤r) (room : exponent r 4+1 ≤ l)
    (lab : Probe n → Fin n → Fin B) (out : Fin n → Fin B → Probe n → Bool)
    (ok : ∀ T ∈ F, ∀ S : Probe n, S.card ≤ 4 →
      ((T ∩ S).filter fun i ↦ out i (lab T i) S = true).card =
        if T ∩ S = ∅ then 0 else 1) :
    n^exponent r 4 ≤ factor4 r l * width n ^ (exponent r 4 - 2) * B := by
  have pos : 0<n := by omega
  by_cases big : n^exponent r 4 ≤ B
  · apply big.trans
    exact Nat.le_mul_of_pos_left _ (by unfold factor4 width;positivity)
  obtain ⟨b,f,enc,cap,hf,h⟩ := fallback F lab out ok r
  have low : b ≤ 2*n^r := by
    have lim : n^exponent r 4 ≤ n^r := Nat.pow_le_pow_right pos (by omega)
    omega
  have bound := pack_four lv hn pr lr room lab f enc low hf h
  have res := cancel lv pos room (t := min 2 (exponent r 4)) (k := secondBound r)
    (d := price r) (m := width n) (B := B) (M := colorCost r) bound
  rw [show exponent r 4 - min 2 (exponent r 4) = exponent r 4 - 2 by omega] at res
  exact res.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end Evaluation
end LocalChoice
