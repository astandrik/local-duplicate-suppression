module

public import LocalChoice.Dimension

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Near
open Match
variable {I : Type} [Fintype I] {n r B q k p : ℕ}

open Geometry Filter Topology
variable {d : ℕ}

theorem strict_best {c : Fin n → Vec d}
    (norm : ∀ i, dot (c i) (c i) = 1) (inj : Function.Injective c)
    {i j} (ne : i ≠ j) : dot (c i) (c j) < 1 := by
  have h := norm_pos (sub_ne_zero.mpr (inj.ne ne))
  rw [sub_left,sub_right,sub_right,norm,norm,comm (c j) (c i)] at h
  linarith

theorem generic {c : Fin n → Vec d}
    (norm : ∀ i, dot (c i) (c i) = 1) (inj : Function.Injective c) (i : Fin n) :
    ∃ u, Function.Injective (fun j ↦ dot u (c j)) ∧
      ∀ j, i ≠ j → dot u (c i) < dot u (c j) := by
  let J := {z : Fin n × Fin n // z.1 ≠ z.2}
  let H (z : J) : Vec d →ₗ[ℝ] ℝ := {
    toFun := fun x ↦ dot x (c z.val.1) - dot x (c z.val.2)
    map_add' := fun x y ↦ by simp [dot,add_mul,sum_add_distrib];ring
    map_smul' := fun a x ↦ by simp [mul_sub] }
  have proper (z) : LinearMap.ker (H z) ≠ ⊤ := by
    intro eq
    have m : c z.val.1 ∈ LinearMap.ker (H z) := eq.symm ▸ Submodule.mem_top
    have e : dot (c z.val.1) (c z.val.1) - dot (c z.val.1) (c z.val.2) = 0 :=
      LinearMap.mem_ker.mp m
    rw [norm] at e
    exact (strict_best norm inj z.property).ne' (sub_eq_zero.mp e)
  let P (x : Vec d) := ∀ j, i ≠ j → dot x (c i) < dot x (c j)
  have first : P ((-1 : ℝ) • c i) := by
    intro j ne
    rw [mul_left,mul_left,norm]
    simpa using strict_best norm inj ne
  have stable (x) (hx : P x) (v : Vec d) : ∀ᶠ ε in 𝓝 (0:ℝ), P (x+ε • v) := by
    apply eventually_all.mpr
    intro j
    by_cases ne : i ≠ j
    · have cont (k) : Continuous (fun a : ℝ ↦ dot (x+a • v) (c k)) := by
        unfold dot
        fun_prop
      have e : dot (x+(0 : ℝ) • v) (c i) < dot (x+(0 : ℝ) • v) (c j) :=
        by simpa using hx j ne
      have lt := ((cont i).tendsto 0).eventually_lt ((cont j).tendsto 0) e
      exact lt.mono fun _ h _ ↦ h
    exact Eventually.of_forall fun _ n ↦ (ne n).elim
  obtain ⟨x,hx,avoid⟩ := Shallow.avoid_subspaces _ proper P ⟨_,first⟩ stable
  refine ⟨x,?_,hx⟩
  intro j k eq
  by_contra ne
  apply avoid ⟨(j,k),ne⟩
  show dot x (c j) - dot x (c k) = 0
  exact sub_eq_zero.mpr eq

theorem top_exists {c : Fin n → Vec d} {x : Vec d} (hp : p ≤ n)
    (inj : Function.Injective (fun j ↦ dot x (c j))) :
    ∃ S, S.card = p ∧ Top c x S := by
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (s := (univ : Probe n))
    (show p ≤ _ by rwa [card_fin])
  let f := fun j ↦ dot x (c j)
  obtain ⟨T,mt,best⟩ := exists_max_image (placements n p) (fun T ↦ ∑ j ∈ T, f j)
    ⟨S,mem_placements.mpr size⟩
  have card := mem_placements.mp mt
  refine ⟨T,card,?_⟩
  intro i mi j nj
  have fresh : j ∉ T.erase i := fun h ↦ nj (mem_of_mem_erase h)
  have count : (insert j (T.erase i)).card = p := by
    rw [card_insert_of_notMem fresh,card_erase_of_mem mi,← card]
    have := card_pos.mpr ⟨i,mi⟩
    omega
  have le := best _ (mem_placements.mpr count)
  simp only [sum_insert fresh] at le
  have e := sum_erase_add T f mi
  change f j < f i
  exact lt_of_le_of_ne (by linarith) (fun h ↦ nj ((inj h).symm ▸ mi))

theorem omission {c : Fin n → Vec d} (hp : 0 < p) (pn : p < n)
    (norm : ∀ i, dot (c i) (c i) = 1) (inj : Function.Injective c) (i : Fin n) :
    ∃ (S : Probe n) (x : Vec d), S.card = p ∧ i ∉ S ∧ dot x x = 1 ∧ Top c x S := by
  obtain ⟨u,distinct,worst⟩ := generic norm inj i
  obtain ⟨S,size,top⟩ := top_exists pn.le distinct
  obtain ⟨j,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Probe n).card by rw [card_fin,size]; exact pn)
  have outside : i ∉ S := by
    intro inside
    exact (worst j (fun e ↦ out (e ▸ inside))).not_ge (top i inside j out).le
  have nz : u ≠ 0 := by
    obtain ⟨k,m⟩ := card_pos.mp (show 0 < S.card by omega)
    have lt := top k m j out
    intro e
    simp [e] at lt
  refine ⟨S,unit u,size,outside,unit_norm nz,?_⟩
  intro a ma b mb
  simp only [unit,mul_left]
  exact mul_lt_mul_of_pos_left (top a ma b mb)
    (inv_pos.mpr (Real.sqrt_pos_of_pos (norm_pos nz)))

end Near
end LocalChoice
