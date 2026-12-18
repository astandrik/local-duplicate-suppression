module

public import LocalChoice.Positions

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Transversal
open Geometry Match Regular
variable {n m d r s p B : ℕ}

variable (e : Slot n r ≃ Fin n)

theorem size {T : Probe n} (ok : separate e T) : T.card ≤ r := by
  have h := card_le_univ (T.image (plane e))
  rwa [card_image_of_injOn ok,Fintype.card_fin] at h

theorem realize (hn : 8*r ≤ n) {T : Probe n} (ok : separate e T) (live : T.Nonempty) :
    ∃ v, dot v v = 1 ∧ Gap (book e) (margin n r) v T := by
  have small := size e ok
  have count := card_pos.mpr live
  have rp : 0<r := by omega
  have np : 0<n := by omega
  let L := Real.sqrt (T.card:ℝ)
  have pos : 0<L := Real.sqrt_pos.mpr (by exact_mod_cast count)
  have cap : L ≤ r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have sq : T.card ≤ r^2 := by nlinarith
    exact_mod_cast sq
  have allowance : margin n r ≤ L⁻¹ * (4/(n:ℝ)^2) := by
    unfold margin
    field_simp
    linarith
  have nz : total e T ≠ 0 := by
    intro zero
    have h := total_norm e ok
    rw [zero,dot_zero] at h
    have : (0:ℝ) < T.card := by exact_mod_cast count
    linarith
  refine ⟨unit _,unit_norm nz,L⁻¹ * (1 - 4/(n:ℝ)^2),?_,?_⟩
  · intro i m
    rw [unit,mul_left,total_norm e ok,active e ok m]
    change _ ≤ L⁻¹ * 1
    linarith
  intro j m
  rw [unit,mul_left,total_norm e ok]
  have le := mul_le_mul_of_nonneg_left (inactive e hn rp ok m) (inv_pos.mpr pos).le
  change L⁻¹ * _ ≤ _
  rw [show 8/(n:ℝ)^2 = 2*(4/(n:ℝ)^2) by ring] at le
  linarith

/-- If there is one unused name in every plane, a partial probe can be
completed to an exact size without changing its intersection with any row. -/
theorem complete (dummy : Fin r → Fin n) (inPlane : ∀ j, plane e (dummy j) = j)
    (F : Finset (Probe n)) (unused : ∀ T ∈ F, ∀ j, dummy j ∉ T)
    (pr : p ≤ r) (S : Probe n) (ok : separate e S) (sm : S.card ≤ p) :
    ∃ Q : Probe n, Q.card=p ∧ separate e Q ∧ ∀ T ∈ F, T ∩ Q = T ∩ S := by
  have space : p-S.card ≤ (S.image (plane e))ᶜ.card := by
    rw [card_compl,Fintype.card_fin,card_image_of_injOn ok];omega
  obtain ⟨A,rest,count⟩ := exists_subset_card_eq space
  have inj : Function.Injective dummy := Function.LeftInverse.injective inPlane
  have out (j) (m : j ∈ A) : j ∉ S.image (plane e) := mem_compl.mp (rest m)
  have different (i) (mi : i ∈ S) (j) (mj : j ∈ A.image dummy) :
      plane e i ≠ plane e j := by
    obtain ⟨k,m,rfl⟩ := mem_image.mp mj
    rw [inPlane]
    exact fun eq ↦ out k m (mem_image.mpr ⟨i,mi,eq⟩)
  have dis : Disjoint S (A.image dummy) :=
    disjoint_left.mpr fun _ a b ↦ different _ a _ b rfl
  refine ⟨S ∪ A.image dummy,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,card_image_of_injective _ inj,count]
    omega
  · intro i mi j mj eq
    rcases mem_union.mp mi with a|a <;> rcases mem_union.mp mj with b|b
    · exact ok a b eq
    · exact (different _ a _ b eq).elim
    · exact (different _ b _ a eq.symm).elim
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    obtain ⟨y,_,rfl⟩ := mem_image.mp b
    rw [inPlane,inPlane] at eq
    rw [eq]
  intro T m
  ext i
  simp only [mem_inter,mem_union]
  constructor
  · rintro ⟨mt,h|h⟩
    · exact ⟨mt,h⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (unused T m j mt).elim
  exact fun h ↦ ⟨h.1,Or.inl h.2⟩

end Transversal
end LocalChoice
