module

public import LocalChoice.Joint
public import LocalChoice.Transfer

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Boundary
open Geometry
variable {n k r m d B : ℕ}

theorem exp_five : exponent 5 3 = 3 := by
  have lo := Cyclic.lower_extremal (by decide : 0 < 5) (Or.inl rfl : 3=3 ∨ 3=4)
  have zero : degreePossible 5 3 0 := by
    obtain ⟨D,ok,_⟩ := realize 5 3 (by decide)
    exact ⟨D,ok,fun _ ↦ Nat.zero_le _⟩
  obtain ⟨D,ok,high⟩ : degreePossible 5 3 (extremal 5 3) :=
    Nat.findGreatest_spec (Nat.zero_le 5) zero
  have cap : extremal 5 3 < 2 := by
    by_contra! large
    obtain ⟨none,anti,tri,_⟩ := (Paper.avoid_iff (.inl rfl)).mp ok
    let back (i) := univ.filter fun j ↦ D j i
    have each (i) : (back i).card ≤ 1 := by
      have live : (univ.filter (D i)).Nonempty := card_pos.mp (by
        change 0 < LocalChoice.degree D i
        exact lt_of_lt_of_le (by omega) (high i))
      obtain ⟨j,mj⟩ := live
      have ij := (mem_filter.mp mj).2
      have sub : insert i (back i) ⊆ known D j := by
        intro k mk
        apply mem_known.mpr
        rcases mem_insert.mp mk with rfl|m
        · exact ⟨fun e ↦ none _ (e ▸ ij),anti _ _ ij⟩
        have ki := (mem_filter.mp m).2
        exact ⟨fun e ↦ anti _ _ ij (e ▸ ki),tri _ _ _ ki ij⟩
      have b := card_le_card sub
      rw [card_insert_of_notMem (show i ∉ back i by simp [back,none])] at b
      have := known_card ok (by decide) j
      have := high j
      omega
    have flip : ∑ i, (back i).card = ∑ i, LocalChoice.degree D i := by
      simp only [LocalChoice.degree,back,card_filter]
      exact sum_comm
    have low := sum_le_sum (s := univ) (fun i _ ↦ large.trans (high i))
    have lim := sum_le_sum (s := univ) (fun i _ ↦ each i)
    rw [flip] at lim
    rw [sum_const,card_fin,smul_eq_mul] at low lim
    omega
  unfold exponent
  omega

/-- In dimension nine, three probes and five copies force exponent three. -/
theorem dimension_nine (hn : 16 ≤ n) :
    (∀ c : Fin n → Vec 9, vectorWorks c 5 (cost 5 9 * n^3) (fun _ ↦ True)) ∧
    (∃ c : Fin n → Vec 9, Function.Injective c ∧ (∀ i, dot (c i) (c i)=1) ∧
      ∀ B, vectorWorks c 5 B (fun p ↦ p=3) → n^3 ≤ Evaluation.charge 5 3 4 * B) := by
  refine ⟨dimension_upper (by decide) (by decide) (by omega),?_⟩
  have sel : 3=2 ∨ 3=3 ∨ 3=4 := by simp
  have pow : Evaluation.rate 5 3 = 3 :=
    (Evaluation.rate_eq (by decide : 0<5) sel).trans exp_five
  obtain ⟨c,inj,norm,all⟩ := Evaluation.transfer (by decide : 2≤5)
    (by decide : 0<4) (by decide) hn
  have low := all 3 sel (by decide) (by rw [pow])
  rw [pow] at low
  refine ⟨c,inj,norm,?_⟩
  simpa [Evaluation.loss] using low

end Boundary
end LocalChoice
