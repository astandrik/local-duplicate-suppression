module

public import LocalChoice.Sharper
public import LocalChoice.Threshold

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Paper

/-- Restrict the name set and reserve at most p unused names for padding. -/
theorem pad {m n p r B : ℕ} (space : m+p ≤ n)
    (ok : works n r B (fun x ↦ x = p)) : works m r B (fun x ↦ x ≤ p) := by
  have e : m ≤ n := by omega
  let v : Fin m ↪ Fin n := Fin.castLEEmb e
  let U := (univ : Finset (Fin m)).map v
  have unused : p ≤ (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_fin]
    have sz : U.card = m := by simp [U]
    omega
  let D := fun S : Finset (Fin m) ↦
    (exists_subset_card_eq (show p-S.card ≤ (univ \ U).card from
      (Nat.sub_le _ _).trans unused)).choose
  have dspec (S : Finset (Fin m)) : D S ⊆ univ \ U ∧ (D S).card = p-S.card :=
    (exists_subset_card_eq (show p-S.card ≤ (univ \ U).card from
      (Nat.sub_le _ _).trans unused)).choose_spec
  let extend := fun S : Finset (Fin m) ↦ S.map v ∪ D S
  have avoid (S : Finset (Fin m)) (i : Fin m) : v i ∉ D S := by
    intro h
    exact (mem_sdiff.mp ((dspec S).1 h)).2 (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have preserve (S : Finset (Fin m)) (i : Fin m) : v i ∈ extend S ↔ i ∈ S := by
    simp [extend,avoid S i]
  obtain ⟨tag,act,correct⟩ := ok
  refine ⟨fun C i ↦ tag (C.map v) (v i),fun i z S ↦ act (v i) z (extend S),?_⟩
  intro C S hc hs
  have no : Disjoint (S.map v) (D S) := by
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact avoid S i
  have sz : (extend S).card = p := by
    unfold extend
    rw [card_union_of_disjoint no,card_map,(dspec S).2]
    exact Nat.add_sub_of_le hs
  have eq : C.map v ∩ extend S = (C ∩ S).map v := by
    ext x
    simp only [mem_inter,mem_map]
    constructor
    · rintro ⟨⟨i,h,rfl⟩,m⟩
      exact ⟨i,⟨h,(preserve S i).mp m⟩,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,h.1,rfl⟩,(preserve S i).mpr h.2⟩
  have old := correct (C.map v) (extend S) (by rwa [card_map]) sz
  rw [eq,filter_map,card_map] at old
  simpa only [map_eq_empty,Function.comp_apply] using old

theorem exactly_four (r : ℕ) (hr : 4 ≤ r) :
    let h := r - 1 - maxOut r 4
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 2*r+4 < n →
      (∃ B, works n r B (fun k ↦ k = 4) ∧ B ≤ r*n^h) ∧
      ∀ B, works n r B (fun k ↦ k = 4) →
        n^h ≤ c * ((Nat.log 2 n).sqrt+1)^(h-2) * B := by
  let h := r - 1 - maxOut r 4
  obtain ⟨c,cpos,bounds⟩ := quadruples_sharp r hr
  refine ⟨2^h*c,by positivity,fun n hn ↦ ?_⟩
  obtain ⟨B,⟨lab,ans,good⟩,size⟩ := (bounds n (by omega)).1
  refine ⟨⟨B,⟨lab,ans,fun C S hC hS ↦ good C S hC (le_of_eq hS)⟩,size⟩,?_⟩
  intro b possible
  have low := (bounds (n-4) (by omega)).2 b
    (pad (by omega : n-4+4 ≤ n) possible)
  have grow := Nat.sqrt_le_sqrt (Nat.log_mono_right (b := 2) (Nat.sub_le n 4))
  have inc := Nat.pow_le_pow_left (Nat.succ_le_succ grow) (h-2)
  calc
    n^h ≤ (2*(n-4))^h := Nat.pow_le_pow_left (by omega) _
    _ = 2^h*(n-4)^h := mul_pow _ _ _
    _ ≤ 2^h*(c*((Nat.log 2 n).sqrt+1)^(h-2)*b) := Nat.mul_le_mul_left _
      (low.trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_left c inc)))
    _ = _ := by change _ = 2^h*c*((Nat.log 2 n).sqrt+1)^(h-2)*b; ring

end Paper
end LocalChoice
