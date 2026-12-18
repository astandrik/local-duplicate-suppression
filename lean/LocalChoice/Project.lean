module

public import LocalChoice.Euclidean

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Geometry
variable {n r d : ℕ}

/-- A spherical configuration on a fixed affine hyperplane drops one dimension
without losing any of its strict top-set separations. -/
theorem project_order (hn : 1 < n)
    (c : Fin n → Vec (d+1)) (b : Vec (d+1))
    (norm : ∀ i, dot (c i) (c i) = 1) (plane : ∀ i, dot b (c i) = 1)
    (single : ∀ i : Fin n, ∃ q, Top c q {i}) :
    ∃ v : Fin n → Vec d, (∀ i, dot (v i) (v i) = 1) ∧
      ∀ T : Probe n, T.Nonempty → T.card < n → (∃ q, Top c q T) →
        ∃ q, dot q q = 1 ∧ Top v q T := by
  have nz : b ≠ 0 := by
    intro e
    have bad := plane ⟨0,by omega⟩
    rw [e,dot_zero] at bad
    norm_num at bad
  let s := Real.sqrt (dot b b)
  let z := b - axis d s
  have sp : 0 < s := Real.sqrt_pos_of_pos (norm_pos nz)
  have eq : dot b b = dot (axis d s) (axis d s) := by
    rw [axis_dot]
    simp [axis,s,← pow_two,Real.sq_sqrt (norm_pos nz).le]
  have align : reflect z b = axis d s := reflect_to eq
  let v := fun i ↦ tail (reflect z (c i))
  have head (i) : (reflect z (c i)) 0 = 1 / s := by
    have e := isometry b (c i) z
    rw [align,axis_dot,plane] at e
    exact (eq_div_iff sp.ne').mpr ((mul_comm _ _).trans e)
  have sq (i) : dot (v i) (v i) = 1 - 1 / s * (1 / s) := by
    have e := isometry (c i) (c i) z
    rw [split_dot,head,norm] at e
    exact eq_sub_of_add_eq' e
  have order (T : Probe n) (q) (rq : Top c q T) : Top v (tail (reflect z q)) T := by
    intro i hi j hj
    have lt := rq i hi j hj
    rw [← isometry q (c i) z, ← isometry q (c j) z, split_dot, split_dot, head, head] at lt
    exact lt_of_add_lt_add_left lt
  obtain ⟨u,w⟩ := single ⟨0,by omega⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : j ≠ i := by simp [i,j]
  have some : v i ≠ 0 ∨ v j ≠ 0 := by
    have lt := order _ u w i (mem_singleton_self _) j (by simpa using ne)
    by_contra! bad
    rw [bad.1,bad.2] at lt
    exact lt_irrefl _ lt
  have sqpos : 0 < 1 - 1 / s * (1 / s) := by
    rcases some with e|e
    · rw [← sq i]; exact norm_pos e
    · rw [← sq j]; exact norm_pos e
  have each (a) : v a ≠ 0 := by
    intro e
    have eq' := sq a
    rw [e,dot_zero] at eq'
    exact sqpos.ne eq'
  refine ⟨fun a ↦ unit (v a), fun a ↦ unit_norm (each a), ?_⟩
  rintro T nonempty bound ⟨q,hq⟩
  let p := tail (reflect z q)
  have ot : Top v p T := order _ q hq
  have pn : p ≠ 0 := by
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (univ : Probe n).card by rw [card_fin]; omega)
    intro e
    have lt := ot x hx y hy
    simp [e] at lt
  refine ⟨unit p,unit_norm pn,?_⟩
  intro a ha b hb
  simp only [unit,mul_left,mul_right,sq]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (ot a ha b hb) (inv_pos.mpr (Real.sqrt_pos_of_pos (norm_pos pn))))
    (inv_pos.mpr (Real.sqrt_pos_of_pos sqpos))

theorem remove_constant (hr : 0 < r) (hn : r < n)
    (c : Fin n → Vec (d+1)) (b : Vec (d+1))
    (norm : ∀ i, dot (c i) (c i) = 1) (plane : ∀ i, dot b (c i) = 1)
    (witness : ∀ T : Probe n, T.Nonempty → T.card ≤ r → ∃ q, Top c q T) :
    ∃ v : Fin n → Vec d, Universal v r := by
  obtain ⟨v,hv,transfer⟩ := project_order (by omega : 1 < n) c b norm plane
    (fun i ↦ witness {i} (singleton_nonempty _) (by simpa))
  exact ⟨v,hv,fun T ht size ↦ transfer T ht (size.trans_lt hn) (witness T ht size)⟩

end Geometry
end LocalChoice
