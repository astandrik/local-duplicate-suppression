module

public import LocalChoice.TwoIntervals

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Blocks
open Geometry Intervals Match
variable {n m r B q a b l p : ℕ}

open Near
variable {d : ℕ} {c : Fin n → Vec d}

/-- Several lists omitted together form a group of at most qB response rows. -/
theorem group_count {I : Type} [Fintype I] [Nonempty I] (lt : q<r) (S : I → Probe n)
    (size : ∀ i, (S i).card = q)
    (query : ∀ i, Route c (S i)ᶜ)
    (pairs : ∀ i j, i ≠ j → ∃ T ⊆ S i ∪ S j, T.card=r ∧ Route c T)
    (works : vectorWorks c r B (fun s ↦ s=n-q)) : Fintype.card I ≤ 2^(q*B) := by
  choose v V using query
  obtain ⟨lab,out,ok⟩ := works
  let addr (j : I) : Fin q ≃ ↥(S j) := (equivFinOfCardEq (size j)).symm
  let answer (i : Fin n) (a : Fin B) (x : I) : Bit :=
    if i ∈ (S x)ᶜ ∧ out i a (v x) (S x)ᶜ = true then 1 else 0
  let f (j : I) (y : Fin (q*B)) := answer (addr j (finProdFinEquiv.symm y).1)
    (finProdFinEquiv.symm y).2
  have skip (j z) : f j z j = 0 := by
    simp [f,answer]
  let k : I := Classical.arbitrary I
  have : Nonempty (Near.Odd I) := ⟨⟨Near.δ k,Near.δ_odd k⟩⟩
  have few (w : Near.Odd I) : (univ.filter fun j ↦ kills f j w).card ≤ 1 := by
    have vanishes (j) (dead : kills f j w) (i) (mem : i ∈ S j) (a : Fin B) :
        ∑ x, w.val x * answer i a x = 0 := by
      obtain ⟨z,e⟩ := (addr j).surjective ⟨i,mem⟩
      simpa only [rawReply,f,Equiv.symm_apply_apply,e] using dead (finProdFinEquiv (z,a))
    apply card_le_one.mpr
    intro j mj k mk
    by_contra ne
    obtain ⟨T,sub,hc,u,norm,top⟩ := pairs j k ne
    let l := lab u T
    have hit (x) : ∑ i ∈ T, answer i (l i) x = 1 := by
      have miss : (S x)ᶜ.card = n-q := by rw [card_compl,Fintype.card_fin,size]
      have good := ok _ _ norm (V x).1 _ (S x)ᶜ hc miss top (V x).2
      rw [ite_eq_right (hit_forced hc miss lt)] at good
      have count : (T.filter fun i ↦ i ∈ (S x)ᶜ ∧ out i (l i) (v x) (S x)ᶜ = true).card = 1 := by
        rw [← good]
        congr 1
        ext i
        simp [l,and_assoc]
      simp only [answer,sum_boole,count,Nat.cast_one]
    have h : ∑ i ∈ T, ∑ x, w.val x * answer i (l i) x = 0 := by
      apply sum_eq_zero
      intro i mi
      rcases mem_union.mp (sub mi) with a|a
      · exact vanishes j (mem_filter.mp mj).2 _ a _
      · exact vanishes k (mem_filter.mp mk).2 _ a _
    rw [sum_comm] at h
    simp only [← mul_sum,hit,mul_one,w.property] at h
    exact one_ne_zero h
  have total := average_count univ (kills f) (fun j _ ↦ common f skip j) few
  simpa using total

end Blocks
end LocalChoice
