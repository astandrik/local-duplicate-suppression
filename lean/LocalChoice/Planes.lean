module

public import LocalChoice.Weight

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

def polar (x : ℝ) : Vec 2 := ![cos x,sin x]

theorem polar_dot (x y : ℝ) : dot (polar x) (polar y) = cos (y-x) := by
  simp [dot,polar,Fin.sum_univ_succ,cos_sub,mul_comm]

theorem polar_norm (x : ℝ) : dot (polar x) (polar x) = 1 := by simp [polar_dot]

def pack (u : Fin t → Vec 2) : Vec (2*t) :=
  fun i ↦ u (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1

theorem blocks (u v : Fin t → Vec 2) :
    dot (pack u) (pack v) = ∑ j, dot (u j) (v j) := by
  unfold dot
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := t)),Fintype.sum_prod_type]
  simp only [pack,Equiv.symm_apply_apply]
  rw [sum_comm]

def location (x : Slot n t) :=
  pack fun j : Fin t ↦ if j=x.1 then polar (original (sides n j) x.2.val) else 0

def book (e : Slot n t ≃ Fin n) (i : Fin n) := location (e.symm i)

theorem in_plane (u : Fin t → Vec 2) (x : Slot n t) :
    dot (pack u) (location x) = dot (u x.1) (polar (original (sides n x.1) x.2.val)) := by
  rw [location,blocks,sum_eq_single x.1]
  · simp
  · intro j _ ne
    rw [ite_eq_right ne, Geometry.comm, dot_zero]
  simp

theorem book_norm (e : Slot n t ≃ Fin n) (i) : dot (book e i) (book e i) = 1 := by
  unfold book
  nth_rw 1 [location]
  rw [in_plane]
  simp [polar_norm]

def ray (n s : ℕ) (b : Fin t → ℕ) :=
  pack (fun j ↦ weight n s j • polar (center (sides n j) (quota s j) (b j)))

def aim (n s : ℕ) (b : Fin t → ℕ) := (scale n s t)⁻¹ • ray n s b

theorem ray_norm (n s : ℕ) (b : Fin t → ℕ) :
    dot (ray n s b) (ray n s b) = (scale n s t)^2 := by
  rw [ray,blocks,scale,Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [mul_left,mul_right,polar_norm,mul_one,pow_two]

theorem aim_norm (ht : 0 < t) (ts : t ≤ s) (sn : 2*s ≤ n) (b : Fin t → ℕ) :
    dot (aim n s b) (aim n s b) = 1 := by
  rw [aim,mul_left,mul_right,ray_norm]
  have h := scale_pos ht ts sn
  field_simp

def projection (n s : ℕ) (b : Fin t → ℕ) (j : Fin t) (i : ℕ) :=
  (scale n s t)⁻¹ * (weight n s j * proj (sides n j) (quota s j) (b j) i)

theorem at_slot (e : Slot n t ≃ Fin n) (b : Fin t → ℕ) (x : Slot n t) :
    dot (aim n s b) (book e (e x)) = projection n s b x.1 x.2.val := by
  rw [book,Equiv.symm_apply_apply,aim,mul_left,ray,in_plane,mul_left,polar_dot]
  rfl

theorem threshold_cancel (ts : t ≤ s) (sn : 2*s ≤ n) (j : Fin t) :
    weight n s j * threshold (sides n j) (quota s j) = 1 :=
  inv_mul_cancel₀ (threshold_pos ts sn j).ne'

theorem book_injective (e : Slot n t ≃ Fin n) (ht : 2*t ≤ n) :
    Function.Injective (book e) := by
  intro i j same
  suffices Function.Injective (location (n := n) (t := t)) by
    exact e.symm.injective (this same)
  intro x y xy
  have one : dot (location x) (location y) = 1 := by
    rw [xy]
    simpa [book] using book_norm e (e y)
  rcases x with ⟨a,u⟩
  rcases y with ⟨b,v⟩
  nth_rw 1 [location] at one
  rw [in_plane] at one
  dsimp only at one
  by_cases sameBlock : b=a
  · subst b
    rw [ite_eq_left rfl,polar_dot] at one
    by_cases uv : u=v
    · rw [uv]
    have hn := enough le_rfl ht a
    have miss : ¬ (u.val ≤ v.val ∧ v.val < u.val+1) := by omega
    have off := arc_outside zero_lt_one u.isLt v.isLt miss
    have e1 : proj (sides n a) 1 u.val v.val = 1 := by
      have offcenter : center (sides n a) 1 u.val = original (sides n a) u.val :=
        by simp [center,original]
      rw [proj,offcenter]
      exact one
    have g := gap zero_lt_one (by omega : 2*1 ≤ sides n a)
    have e2 : A (sides n a) 1 = 1 := by simp [A,phase]
    have gt : 0 < 8/(sides n a:ℝ)^2 := by positivity
    exfalso
    linarith
  rw [ite_eq_right sameBlock,dot_zero] at one
  exact (zero_ne_one one).elim

end Regular
end LocalChoice
