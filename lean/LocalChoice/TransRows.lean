module

public import LocalChoice.Separate

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Transversal
open Geometry Match Regular
variable {n m d r s p B : ℕ}

variable (e : Slot n r ≃ Fin n)

def width (n r : ℕ) := n/(4*r)
abbrev Index (n r : ℕ) := Row r (width n r)
def offsets (x : Index n r) := fun j ↦ (x j).val
def C (e : Slot n r ≃ Fin n) (x : Index n r) := Window e r (offsets x)
def F (e : Slot n r ≃ Fin n) := univ.image (C e)

theorem one (j : Fin r) : quota r j = 1 := by
  have rp : 0<r := Nat.zero_lt_of_lt j.isLt
  simp [quota,Nat.div_self rp]

theorem room (hn : 8*r ≤ n) (j : Fin r) : width n r + 4 ≤ sides n j := by
  have rp : 0<r := Nat.zero_lt_of_lt j.isLt
  have m : 2 ≤ width n r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h : 2*width n r ≤ n/2/r := by
    refine (Nat.le_div_iff_mul_le rp).mpr ?_
    have u : 4*r*width n r ≤ n := Nat.mul_div_le _ _
    have eq : 4*r*width n r = 2*(2*width n r*r) := by ring
    omega
  have := balance2 n j
  omega

theorem inside (hn : 8*r ≤ n) (x : Index n r) : Inside n r (offsets x) := by
  intro j
  rw [one]
  exact (x j).isLt.trans_le ((Nat.le_add_right _ 4).trans (room hn j))

theorem belongs (x : Index n r) (j : Fin r) (u : Fin (sides n j)) :
    e ⟨j,u⟩ ∈ C e x ↔ u.val = (x j).val := by
  rw [C,window_mem]
  simp only [one,offsets]
  omega

theorem sep (x : Index n r) : separate e (C e x) := by
  intro a ha b hb eq
  change a ∈ C e x at ha
  change b ∈ C e x at hb
  obtain ⟨⟨j,u⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨k,v⟩,rfl⟩ := e.surjective b
  simp only [plane,Equiv.symm_apply_apply] at eq
  subst k
  rw [belongs] at ha hb
  rw [Fin.ext (ha.trans hb.symm)]

theorem inj (hn : 8*r ≤ n) : Function.Injective (C e) := by
  intro x y eq
  funext j
  let u : Fin (sides n j) := ⟨(x j).val,by have := (x j).isLt; have := room hn j;omega⟩
  have mx := (belongs e x j u).mpr rfl
  rw [eq,belongs] at mx
  exact Fin.ext mx

theorem dummies (hn : 8*r ≤ n) :
    ∃ dummy : Fin r → Fin n, (∀ j, plane e (dummy j)=j) ∧
      ∀ T ∈ F e, ∀ j, dummy j ∉ T := by
  let d (j : Fin r) : Fin (sides n j) := ⟨width n r,by have := room hn j;omega⟩
  refine ⟨fun j ↦ e ⟨j,d j⟩,fun j ↦ by simp [plane],?_⟩
  intro T mt j
  obtain ⟨x,_,rfl⟩ := mem_image.mp mt
  rw [belongs]
  exact (x j).isLt.ne'

theorem design (hr : 0<r) (hn : 8*r ≤ n) :
    ∃ U, Evaluation.Design r r U (F e) := by
  let j : Fin r := ⟨0,hr⟩
  let u (a : Fin 4) : Fin (sides n j) := ⟨width n r+a.val,by have := room hn j;omega⟩
  let dummy (a : Fin 4) := e ⟨j,u a⟩
  have di : Function.Injective dummy := by
    intro a b eq
    have h : u a = u b := by simpa using e.injective eq
    have h' : width n r+a.val = width n r+b.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel h')
  let D := univ.image dummy
  have len (T) (m : T ∈ F e) : T.card=r := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact window_size e hr (inside hn x)
  refine ⟨Dᶜ,?_,?_,len,?_,?_⟩
  · rw [compl_compl,show D = univ.image dummy from rfl,card_image_of_injective _ di,card_fin]
  · have wide : n ≤ (8*r)*width n r := by
      have hi : 2 ≤ width n r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have a := Nat.mod_lt n (show 0 < 4*r by omega)
      have b : n%(4*r)+4*r*width n r=n := Nat.mod_add_div _ _
      have := Nat.mul_le_mul_left (4*r) hi
      rw [show 8*r*width n r = 2*(4*r*width n r) by ring];omega
    have rate : 8*r ≤ Evaluation.volume r r := by
      have q : 1 ≤ ∑ j : Fin r, r^j.val := by
        have := single_le_sum (s := univ) (f := fun j : Fin r ↦ r^j.val)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
        simpa [j] using this
      unfold Evaluation.volume Evaluation.budget
      nlinarith
    have card : (F e).card = width n r ^ r := by
      rw [F,card_image_of_injective _ (inj e hn),card_univ]
      simp [Index,Row]
    rw [card,← mul_pow]
    exact Nat.pow_le_pow_left (wide.trans (Nat.mul_le_mul_right _ rate)) _
  · intro T h i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    apply mem_compl.mpr
    intro mi
    obtain ⟨a,_,rfl⟩ := mem_image.mp mi
    have c := (belongs e x j (u a)).mp hi
    dsimp [u] at c
    have := (x j).isLt
    omega
  intro T mt V mv A sub sub' count
  exact (eq_of_subset_of_card_le sub ((len T mt).le.trans count)).symm.trans
    (eq_of_subset_of_card_le sub' ((len V mv).le.trans count))

end Transversal
end LocalChoice
