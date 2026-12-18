module

public import LocalChoice.Robust
public import LocalChoice.SmallExtension
public import LocalChoice.EvalFour

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Transversal
open Geometry Match Regular
variable {n m d r s p B : ℕ}

variable (e : Slot n r ≃ Fin n)

def plane (i : Fin n) := (e.symm i).1
def separate (A : Probe n) := Set.InjOn (plane e) A

theorem independent {i j : Fin n} (ne : plane e j ≠ plane e i) :
    dot (book e i) (book e j) = 0 := by
  unfold plane at ne
  unfold book
  nth_rw 1 [location]
  rw [in_plane,ite_eq_right ne,dot_zero]

theorem near (hn : 8*r ≤ n) (hr : 0<r) {i j : Fin n} (ne : i ≠ j) :
    dot (book e i) (book e j) ≤ 1 - 8/(n:ℝ)^2 := by
  have np : (3:ℝ) ≤ n := by exact_mod_cast (by omega : 3≤n)
  by_cases diff : plane e j ≠ plane e i
  · rw [independent e diff]
    have h : (0:ℝ)<n := by linarith
    field_simp
    nlinarith
  obtain ⟨⟨g,u⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨h,v⟩,rfl⟩ := e.surjective j
  simp only [plane,Equiv.symm_apply_apply,not_not] at diff
  subst h
  have uv : u ≠ v := fun eq ↦ ne (by rw [eq])
  have miss : ¬ (u.val ≤ v.val ∧ v.val < u.val+1) := by omega
  have lt := arc_outside zero_lt_one u.isLt v.isLt miss
  have h := enough le_rfl (by omega : 2*r≤n) g
  have lim := gap zero_lt_one (by omega : 2*1 ≤ sides n g)
  have offcenter : center (sides n g) 1 u.val = original (sides n g) u.val :=
    by simp [center,original]
  rw [proj,offcenter] at lt
  have a : A (sides n g) 1 = 1 := by simp [A,phase]
  have pos : (0:ℝ) < sides n g := by exact_mod_cast (by omega : 0 < sides n g)
  have b : 8/(n:ℝ)^2 ≤ 8/(sides n g:ℝ)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ pos.le (by exact_mod_cast sides_cap (n := n) g) _)
  simp only [book,Equiv.symm_apply_apply]
  nth_rw 1 [location]
  rw [in_plane]
  dsimp only
  rw [ite_eq_left rfl,polar_dot]
  linarith

def total (T : Probe n) := ∑ i ∈ T, book e i

theorem dot_total (T : Probe n) (v : Vec (2*r)) :
    dot (total e T) v = ∑ i ∈ T, dot (book e i) v := by
  unfold total dot
  rw [sum_comm (s := T)]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  congr 1
  exact Finset.sum_apply _ _ _

theorem active {T : Probe n} (ok : separate e T) {i} (m : i ∈ T) :
    dot (total e T) (book e i) = 1 := by
  rw [dot_total,sum_eq_single i,book_norm]
  · intro j hj ne
    exact independent e (fun same ↦ ne (ok hj m same.symm))
  exact fun ne ↦ (ne m).elim

theorem inactive (hn : 8*r ≤ n) (hr : 0<r) {T : Probe n} (ok : separate e T)
    {j} (out : j ∉ T) : dot (total e T) (book e j) ≤ 1-8/(n:ℝ)^2 := by
  rw [dot_total]
  by_cases some : ∃ i ∈ T, plane e j=plane e i
  · obtain ⟨i,mi,eq⟩ := some
    rw [sum_eq_single i]
    · exact near e hn hr (fun g ↦ out (g ▸ mi))
    · intro x mx ne
      exact independent e (fun h ↦ ne (ok mx mi (h.symm.trans eq)))
    exact fun h ↦ (h mi).elim
  rw [sum_eq_zero (fun i m ↦ independent e (fun g ↦ some ⟨i,m,g⟩))]
  have h : (3:ℝ) ≤ n := by exact_mod_cast (by omega : 3≤n)
  have z : (0:ℝ) < n := by linarith
  field_simp
  nlinarith

theorem total_norm {T : Probe n} (ok : separate e T) :
    dot (total e T) (total e T) = T.card := by
  rw [dot_total]
  have eq (i) (mi : i ∈ T) : dot (book e i) (total e T) = 1 := by
    rw [Geometry.comm];exact active e ok mi
  rw [sum_congr rfl eq]
  simp

end Transversal
end LocalChoice
