module

public import LocalChoice.Margin

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

def quota (s : ℕ) (j : Fin t) := s/t + if j.val < s%t then 1 else 0
def sides (n : ℕ) (j : Fin t) := 2*quota (n/2) j + if j.val = 0 then n%2 else 0

theorem quota_sum (ht : 0<t) (s : ℕ) : ∑ j : Fin t, quota s j = s := by
  let a : Fin t := ⟨s%t,Nat.mod_lt s ht⟩
  have filt : univ.filter (fun j : Fin t ↦ j.val < s%t) = Iio a := by
    ext j
    simp [a,Fin.lt_def]
  simp only [quota,sum_add_distrib,sum_const,card_fin,nsmul_eq_mul,Nat.cast_id,sum_boole]
  rw [filt,Fin.card_Iio]
  exact Nat.div_add_mod s t

theorem sides_sum (ht : 0<t) (n : ℕ) : ∑ j : Fin t, sides n j = n := by
  let z : Fin t := ⟨0,ht⟩
  have eq (j : Fin t) : j.val = 0 ↔ j=z := by rw [Fin.ext_iff]
  simp only [sides,sum_add_distrib,← mul_sum,quota_sum ht,eq,Fintype.sum_ite_eq']
  exact Nat.div_add_mod n 2

theorem balance (s : ℕ) (j : Fin t) :
    s/t ≤ quota s j ∧ quota s j ≤ s/t+1 := by
  unfold quota
  split <;> omega

theorem balance2 (n : ℕ) (j : Fin t) :
    2*(n/2/t) ≤ sides n j ∧ sides n j ≤ 2*(n/2/t) + 3 := by
  have h := balance (n/2) j
  unfold sides
  split <;> omega

theorem qmono (rs : r ≤ s) (j : Fin t) : quota r j ≤ quota s j := by
  have le : r/t ≤ s/t := Nat.div_le_div_right rs
  rcases le.eq_or_lt with e|e
  · have parts := Nat.div_add_mod r t
    rw [e] at parts
    have old := Nat.div_add_mod s t
    unfold quota
    split_ifs <;> omega
  exact (balance r j).2.trans ((Nat.succ_le_of_lt e).trans (balance s j).1)

theorem qpos (ts : t ≤ s) (j : Fin t) : 0 < quota s j := by
  have tpos : 0 < t := Nat.zero_lt_of_lt j.isLt
  exact lt_of_lt_of_le ((Nat.le_div_iff_mul_le tpos).mpr (by simpa) : 1 ≤ s/t)
    (balance s j).1

theorem half (sn : 2*s ≤ n) (j : Fin t) : 2*quota s j ≤ sides n j := by
  have h := qmono (show s ≤ n/2 by omega) j
  unfold sides
  omega

def length (n t r : ℕ) := n/(2*t) - r/t

theorem space (ht : 0<t) (tr : t ≤ r) (hn : 8*r ≤ n) :
    0 < length n t r ∧ n ≤ 4*t*length n t r ∧
      ∀ j : Fin t, length n t r + quota r j ≤ quota (n/2) j + 1 := by
  let v := n/(2*t)
  let w := r/t
  have rem := Nat.mod_lt n (show 0 < 2*t by omega)
  have eq : n%(2*t) + 2*t*v = n := Nat.mod_add_div n (2*t)
  have low : 4*w ≤ v := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*t)).mpr
    rw [show 4*w*(2*t) = 8*(w*t) by ring]
    exact (Nat.mul_le_mul_left 8 (Nat.div_mul_le_self r t)).trans hn
  have one : 1 ≤ w := (Nat.le_div_iff_mul_le ht).mpr (by simpa)
  have e : length n t r = v-w := rfl
  refine ⟨by omega,?_,?_⟩
  · have h : 2*t*(v+1) ≤ 2*t*(2*(v-w)) := Nat.mul_le_mul_left _ (by omega)
    rw [e,show 4*t*(v-w) = 2*t*(2*(v-w)) by ring]
    apply le_trans _ h
    rw [mul_add,mul_one]
    omega
  intro j
  have a : quota r j ≤ w+1 := (balance r j).2
  have b : v ≤ quota (n/2) j := by
    rw [show v = n/2/t from (Nat.div_div_eq_div_mul _ _ _).symm]
    exact (balance _ _).1
  omega

theorem enough (ts : t ≤ s) (sn : 2*s ≤ n) (j : Fin t) : 2 ≤ sides n j := by
  have := qpos ts j
  have := half sn j
  omega

theorem sides_cap (j : Fin t) : sides n j ≤ n := by
  have bound : sides n j ≤ ∑ i : Fin t, sides n i := single_le_sum
    (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  rwa [sides_sum (Nat.zero_lt_of_lt j.isLt)] at bound

abbrev Slot (n t : ℕ) := Σ j : Fin t, Fin (sides n j)

def names (n : ℕ) (ht : 0 < t) : Slot n t ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simp [Slot,Fintype.card_sigma,sides_sum ht])

end Regular
end LocalChoice
