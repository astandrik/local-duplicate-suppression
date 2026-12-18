module

public import LocalChoice.Offsets

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Shallow
variable {I : Type} [Fintype I] {d r : ℕ} {V : Space I} {b : I → ℝ} {T : Finset I}

/-- A nonzero feasible line through a candidate reaches a new equality. -/
theorem slide {x v : ↥V} (ok : Weak b x T)
    (nz : v ≠ 0) (vanish : ∀ i ∈ tight b x, v.val i = 0) :
    ∃ y : ↥V, Weak b y T ∧ tight b x ⊂ tight b y := by
  let S := univ.filter fun i ↦ v.val i ≠ 0
  have someVel : S.Nonempty := by
    by_contra h
    apply nz
    ext i
    by_contra h'
    exact h ⟨i,mem_filter.mpr ⟨mem_univ i,h'⟩⟩
  let time (i : I) := (b i - x.val i) / v.val i
  obtain ⟨j,mj,least⟩ := exists_min_image S (fun i ↦ |time i|) someVel
  have vj := (mem_filter.mp mj).2
  let y := x + time j • v
  have changeAt (i) : y.val i = x.val i + time j * v.val i := rfl
  have form (i) (hi : v.val i ≠ 0) : time i * v.val i = b i - x.val i :=
    div_mul_cancel₀ _ hi
  have bd (i) : |time j * v.val i| ≤ |b i - x.val i| := by
    by_cases hi : v.val i = 0
    · simp [hi]
    rw [← form i hi, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (least i (mem_filter.mpr ⟨mem_univ i,hi⟩)) (abs_nonneg _)
  have sub : tight b x ⊆ tight b y := by
    intro i hi
    rw [mem_tight,changeAt,vanish i hi,mul_zero,add_zero]
    exact mem_tight.mp hi
  refine ⟨y,?_,(ssubset_iff_of_subset sub).mpr ⟨j,?_,fun h ↦ vj (vanish j h)⟩⟩
  · intro i
    have h := bd i
    rw [changeAt]
    constructor
    · intro hi
      rw [abs_of_nonpos (sub_nonpos.mpr ((ok i).1 hi))] at h
      linarith [(abs_le.mp h).1]
    · intro hi
      rw [abs_of_nonneg (sub_nonneg.mpr ((ok i).2 hi))] at h
      linarith [(abs_le.mp h).2]
  · rw [mem_tight, changeAt,form j vj]
    ring

theorem vertex (e : ∃ x : ↥V, Strict b x T) :
    ∃ x : ↥V, Weak b x T ∧ Function.Injective (project V (tight b x)) := by
  let F := univ.filter fun A ↦ ∃ x : ↥V, Weak b x T ∧ tight b x = A
  have nonempty : F.Nonempty := by
    obtain ⟨x,h⟩ := e
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,x,fun i ↦
      ⟨fun hi ↦ ((h i).1 hi).le,fun hi ↦ ((h i).2 hi).le⟩,rfl⟩⟩
  obtain ⟨A,ma,largest⟩ := exists_max_image F Finset.card nonempty
  obtain ⟨x,hx,rfl⟩ := (mem_filter.mp ma).2
  refine ⟨x,hx,?_⟩
  intro u v eq
  by_contra ne
  have zero (i) (hi : i ∈ tight b x) : (u-v).val i = 0 :=
    sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩)
  obtain ⟨y,hy,more⟩ := slide hx (sub_ne_zero.mpr ne) zero
  exact (card_lt_card more).not_ge
    (largest _ (mem_filter.mpr ⟨mem_univ _,y,hy,rfl⟩))

end Shallow
end LocalChoice
