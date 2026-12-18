module

public import LocalChoice.Vector

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Pair
variable {n r p B : ℕ}

theorem two {α : Type} {D : Relation α} (anti : ∀ i j, D i j → ¬D j i) :
    ShortFree 2 D := by
  intro P live small
  by_contra! none
  obtain ⟨i,hi⟩ := live
  obtain ⟨j,hj,e⟩ := none i hi
  obtain ⟨k,hk,f⟩ := none j hj
  have a : i ≠ j := by rintro rfl; exact anti _ _ e e
  have b : j ≠ k := by rintro rfl; exact anti _ _ f f
  have c : i ≠ k := by rintro rfl; exact anti _ _ e f
  have sub : ({i,j,k} : Finset α) ⊆ P :=
    insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have le := (card_le_card sub).trans small
  simp [a,b,c] at le

theorem antisymm {D : Relation (Fin r)} (hp : 2 ≤ p) (free : ShortFree p D)
    (i j : Fin r) (e : D i j) (f : D j i) : False := by
  obtain ⟨k,hk,h⟩ := free {i,j} ⟨i,by simp⟩
    ((card_insert_le _ _).trans (by rw [card_singleton]; omega))
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact h j (by simp) f
  exact h i (by simp) e

theorem upper_degree (hr : 0 < r) (hp : 2 ≤ p) :
    extremal r p ≤ (r-1)/2 := by
  have zero : degreePossible r p 0 := by
    obtain ⟨D,ok,_⟩ := realize r p (by omega)
    exact ⟨D,ok,fun _ ↦ Nat.zero_le _⟩
  obtain ⟨D,ok,high⟩ : degreePossible r p (extremal r p) :=
    Nat.findGreatest_spec (Nat.zero_le r) zero
  let back (i) := univ.filter fun j ↦ D j i
  have each (i) : degree D i + (back i).card ≤ r-1 := by
    have sub : back i ⊆ known D i := by
      intro j hj
      have e := (mem_filter.mp hj).2
      exact mem_known.mpr ⟨fun eq ↦ ok.irrefl (by omega) i (eq ▸ e),antisymm hp ok _ _ e⟩
    have : (back i).card ≤ _ := card_le_card sub
    have z := known_card ok (by omega) i
    omega
  have flip : ∑ i, (back i).card = ∑ i, degree D i := by
    simp only [degree,back,card_filter]
    exact sum_comm
  have bound := sum_le_sum (s := univ) (fun i _ ↦ each i)
  rw [sum_add_distrib,flip,sum_const,card_fin,smul_eq_mul] at bound
  have low := sum_le_sum (s := univ) (fun i _ ↦ high i)
  rw [sum_const,card_fin,smul_eq_mul] at low
  have mul : r * (2*extremal r p) ≤ r*(r-1) := by
    rw [← mul_assoc,mul_comm r 2,mul_assoc]
    omega
  have := Nat.le_of_mul_le_mul_left mul hr
  omega

theorem pair_exp (hr : 0 < r) : exponent r 2 = r/2 := by
  have cap := upper_degree hr (by decide : 2 ≤ 2)
  have lt : (r-1)/2 < r := by omega
  have low : (r-1)/2 ≤ extremal r 2 := by
    apply Nat.le_findGreatest lt.le
    refine ⟨Cyclic.forward _,two ?_,fun i ↦ Cyclic.plentiful i lt⟩
    rintro i j ⟨a,_,_,e⟩ ⟨b,_,_,f⟩
    omega
  unfold exponent
  omega

theorem lower {f : Code n B} (hr : 0 < r) (hn : 2*r < n)
    (ok : Correct f r (fun k ↦ k = 2)) :
    n^(r/2) ≤ (2^r * r.factorial * 1 * r^(r/2)) * 1^(r/2) * B := by
  rw [← pair_exp hr]
  apply count_to_power hn (exponent_lt hr 2)
  rw [one_mul,mul_one,← placements_card]
  apply count_lists f (rep f r) (rep_size f r)
  intro C hc
  have eq := mem_placements.mp hc
  refine ⟨eq,lift_witness hr (by decide : 1 ≤ 2) eq ?_⟩
  intro v inj mem
  apply two
  intro i j miss out
  have ne := inj.ne miss.1
  let S : Probe n := {v i, v j}
  have size : S.card = 2 := by simp [S,ne]
  have a := ok.sole eq (mem i) size (show v i ∈ S by simp [S]) (by
    intro k mk inR
    simp only [S,mem_insert,mem_singleton] at mk
    exact mk.resolve_right (fun e ↦ miss.2 (e ▸ inR)))
  apply ok.exclude eq size (mem i) (by simp [S]) (mem j) (by simp [S]) ne a
  apply ok.sole eq (mem j) size (by simp [S])
  intro k mk inR
  simp only [S,mem_insert,mem_singleton] at mk
  exact mk.resolve_left (fun e ↦ out.2 (e ▸ inR))

theorem pairs (hr : 2 ≤ r) (hn : 2*r < n) :
    (∃ B, Paper.works n r B (fun k ↦ k = 2) ∧ B ≤ r*n^(r/2)) ∧
    (∀ B, Paper.works n r B (fun k ↦ k = 2) →
      n^(r/2) ≤ (2^r * r.factorial * r^(r/2)) * B) := by
  have pos : 0<n := by omega
  have rp : 0<r := by omega
  simp only [Paper.works_iff pos]
  constructor
  · rw [← pair_exp rp]
    exact upper rp (by decide) pos (fun _ eq ↦ le_of_eq eq)
  rintro B ⟨_,f,ok⟩
  simpa using lower rp hn ok

end Pair
end LocalChoice
