module

public import LocalChoice.Factor

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Groups
open Match
variable {r t m p n : ℕ}

structure Layout (n r p t m : ℕ) where
  place : Row t m → Probe n
  ask : Row t m → Probe n
  base : Row t m → Probe n
  root : Fin n → Fin n
  extra : Fin n → Prop
  place_size : ∀ x, (place x).card = r
  ask_size : ∀ x, (ask x).card = p
  base_size : ∀ x, (base x).card = t
  place_mem : ∀ x i, i ∈ place x ↔ root i ∈ base x
  ask_mem : ∀ x i, i ∈ ask x ↔ i ∈ place x ∧ ¬extra i
  hit : ∀ x y, (place x ∩ ask y).Nonempty ↔ ∃ j, x j = y j

variable (e : Fin r × Fin m ↪ Fin n) (pos : 0 < t)
def role (j : Fin r) : Fin t := if h : j.val<t then ⟨j,h⟩ else ⟨0,pos⟩

theorem role_cast (tr : t ≤ r) (j : Fin t) :
    role pos (j.castLE tr) = j := by simp [role]

def chosen (x : Row t m) (k : ℕ) : Probe n :=
  (univ.filter (fun j : Fin r ↦ j.val<k)).image fun j ↦ e (j,x (role pos j))

theorem chosen_size (x : Row t m) {k : ℕ} (kr : k ≤ r) :
    (chosen e pos x k).card = k := by
  have inj : Function.Injective (fun j : Fin r ↦ e (j,x (role pos j))) :=
    fun _ _ h ↦ congrArg Prod.fst (e.injective h)
  rw [chosen,card_image_of_injective _ inj]
  rcases lt_or_eq_of_le kr with lt|eq
  · have h : univ.filter (fun j : Fin r ↦ j.val<k) = Iio (⟨k,lt⟩ : Fin r) := by
      ext j
      simp [Fin.lt_def]
    rw [h,Fin.card_Iio]
  · subst k; simp

theorem chosen_mem (x : Row t m) (k : ℕ) (j : Fin r) (y : Fin m) :
    e (j,y) ∈ chosen e pos x k ↔ j.val < k ∧ x (role pos j) = y := by
  constructor
  · intro mem
    obtain ⟨i,h,eq⟩ := mem_image.mp mem
    have same := e.injective eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨(mem_filter.mp h).2,rfl⟩
  · rintro ⟨h,eq⟩
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,by rw [eq]⟩

theorem not_chosen (x : Row t m) (k : ℕ) (i : Fin n) (no : ¬∃ w, e w = i) :
    i ∉ chosen e pos x k := by
  intro m
  obtain ⟨j,_,h⟩ := mem_image.mp m
  exact no ⟨_,h⟩

def make (tp : t ≤ p) (pr : p ≤ r) : Layout n r p t m where
  place x := chosen e pos x r
  ask x := chosen e pos x p
  base x := chosen e pos x t
  root := Function.extend e (fun w ↦ e ((role pos w.1).castLE (tp.trans pr),w.2)) id
  extra := Function.extend e (fun w ↦ p ≤ w.1.val) (fun _ ↦ False)
  place_size x := chosen_size e pos x le_rfl
  ask_size x := chosen_size e pos x pr
  base_size x := chosen_size e pos x (tp.trans pr)
  place_mem := by
    intro x i
    by_cases h : ∃ w, e w = i
    · obtain ⟨⟨j,y⟩,rfl⟩ := h
      rw [e.injective.extend_apply]
      simp only [chosen_mem, Fin.val_castLE,role_cast]
      simp
    · rw [Function.extend_apply' _ _ _ h]
      simp [not_chosen e pos x r i h,not_chosen e pos x t i h]
  ask_mem := by
    intro x i
    by_cases h : ∃ w, e w = i
    · obtain ⟨⟨j,y⟩,rfl⟩ := h
      rw [e.injective.extend_apply]
      simp [chosen_mem,and_comm]
    · simp [not_chosen e pos x r i h,not_chosen e pos x p i h]
  hit := by
    intro x y
    constructor
    · rintro ⟨v,h⟩
      obtain ⟨hx,hy⟩ := mem_inter.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact ⟨role pos j,((chosen_mem e pos y p _ _).mp hy).2.symm⟩
    · rintro ⟨j,same⟩
      let i := j.castLE (tp.trans pr)
      have ip : i.val < p := j.isLt.trans_le tp
      have ri : role pos i = j := role_cast pos _ _
      refine ⟨e (i,x j),mem_inter.mpr ⟨?_,?_⟩⟩
      · exact (chosen_mem e pos x _ _ _).mpr ⟨i.isLt,by rw [ri]⟩
      · exact (chosen_mem e pos y _ _ _).mpr ⟨ip,by rw [ri,same]⟩

end Groups
end LocalChoice
