module

public import LocalChoice.Window

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

def scores (c : Fin n → Vec d) (u : Vec d) :=
  univ.val.map fun i ↦ dot u (c i)

theorem scores_perm {c : Fin n → Vec d} {u v : Vec d} (p : Equiv.Perm (Fin n))
    (matchUp : ∀ i, dot u (c (p i)) = dot v (c i)) :
    scores c u = scores c v := by
  unfold scores
  have eq : ((fun i ↦ dot u (c i)) ∘ ⇑p) = (fun i ↦ dot v (c i)) := funext matchUp
  rw [← eq, ← Multiset.map_map,← Equiv.coe_toEmbedding,← map_val,map_univ_equiv]

theorem shifted (i a : ℕ) : proj N l a (i+a) = proj N l 0 i := by
  unfold proj original center phase
  congr 1
  push_cast
  ring

theorem wrapped (i : Fin N) (ha : a < N) :
    proj N l a ((i.val+a)%N) = proj N l 0 i.val := by
  rw [← shifted i.val a]
  by_cases h : i.val+a < N
  · rw [Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (by omega : i.val+a-N < N)]
  have full : original N (i.val+a) = original N (i.val+a-N) + 2*π := by
    have e := phaseN (by omega : 0<N)
    unfold original phase at *
    rw [Nat.cast_sub (by omega)]
    linarith
  unfold proj
  rw [full,add_sub_right_comm,cos_add_two_pi]

def rotate (ha : a < N) : Equiv.Perm (Fin N) :=
  letI : NeZero N := ⟨by omega⟩
  Equiv.addRight ⟨a,ha⟩

theorem rotate_val (ha : a < N) (i : Fin N) :
    (rotate ha i).val = (i.val + a)%N := by
  let _ : NeZero N := ⟨by omega⟩
  exact Fin.val_add i ⟨a,ha⟩

theorem same_scores (e : Slot n t ≃ Fin n) (ts : t ≤ s) {b : Fin t → ℕ}
    (room : Inside n s b) :
    scores (book e) (aim n s b) = scores (book e) (aim n s (0 : Fin t → ℕ)) := by
  have small (j) : b j < sides n j :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (qpos ts j)) (room j)
  let π₀ := Equiv.sigmaCongrRight fun j ↦ rotate (small j)
  refine scores_perm ((e.symm.trans π₀).trans e) ?_
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply,at_slot,projection,π₀,
    Equiv.sigmaCongrRight_apply,rotate_val,wrapped _ (small _),Pi.zero_apply]

theorem offset (e : Slot n t ≃ Fin n) (ht : 0 < t) {b : Fin t → ℕ} {i : Fin n}
    (mem : i ∈ Window e r b) :
    ∃ z : Fin r, dot (aim n r b) (book e i) =
      projection n r 0 (e.symm i).1 z.val := by
  obtain ⟨⟨j,k⟩,rfl⟩ := e.surjective i
  have le : quota r j ≤ r := by
    have h : quota r j ≤ ∑ i : Fin t, quota r i :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
    rwa [quota_sum ht] at h
  rw [window_mem] at mem
  dsimp only at mem
  refine ⟨⟨k.val-b j,by omega⟩,?_⟩
  rw [at_slot,Equiv.symm_apply_apply]
  simp only [projection,Pi.zero_apply,← shifted (k.val-b j) (b j),Nat.sub_add_cancel mem.1]

end Regular
end LocalChoice
