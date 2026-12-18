module

public import LocalChoice.Values

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry Polynomial Match
variable {n m d r k s B : ℕ}

/-- Any k members fix the whole record. The last four names are unused. -/
structure Design (r k : ℕ) (U : Probe n) (F : Finset (Probe n)) : Prop where
  spare : Uᶜ.card = 4
  many : n^k ≤ (volume r k)^k * F.card
  size : ∀ T ∈ F, T.card = r
  contained : ∀ T ∈ F, T ⊆ U
  recover : ∀ T ∈ F, ∀ V ∈ F, ∀ A ⊆ T, A ⊆ V → k ≤ A.card → T=V

abbrev Message (n r k : ℕ) := Row k (alphabet n r k)

variable (hr : 0<r) (hn : 2*r+6 ≤ n) (a : Message n r k)

def post (hr : 0<r) (hn : 2*r+6 ≤ n) (a : Message n r k) (j : Fin r) : Fin n :=
  ⟨evaluate a j.val*r+j.val,lt_of_lt_of_le (safe hr hn a j) (Nat.sub_le _ _)⟩

def row (hr : 0<r) (hn : 2*r+6 ≤ n) (a : Message n r k) : Probe n :=
  univ.image (post hr hn a)

@[simp] theorem group_post (j) : group r (post hr hn a j) = j.val := by
  simp only [group,post,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.isLt]

@[simp] theorem value_post (j) :
    localValue r (post hr hn a j) = evaluate a j.val := by
  simp only [localValue,post,add_comm _ j.val, Nat.add_mul_div_right _ _ hr,
    Nat.div_eq_of_lt j.isLt,zero_add]

theorem row_size : (row hr hn a).card = r := by
  have inj : Function.Injective (post hr hn a) := by
    intro i j eq
    have h := congrArg (group r) eq
    simp only [group_post] at h
    exact Fin.ext h
  rw [row,card_image_of_injective _ inj,card_fin]

theorem row_iff (i : Fin n) :
    i ∈ row hr hn a ↔ evaluate a (group r i) = localValue r i := by
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp
  intro e
  let j : Fin r := ⟨group r i,Nat.mod_lt _ hr⟩
  exact mem_image.mpr ⟨j,mem_univ _,addr_inj (group_post hr hn a j)
    ((value_post hr hn a j).trans e)⟩

theorem recover (hk : 0<k) (b : Message n r k) (A : Probe n)
    (ma : A ⊆ row hr hn a) (mb : A ⊆ row hr hn b) (size : k ≤ A.card) : a=b := by
  apply unique hk A size (group r)
  · intro i hi j hj eq
    apply addr_inj eq
    rw [← (row_iff hr hn a _).mp (ma hi), ← (row_iff hr hn a _).mp (ma hj),eq]
  exact fun i h ↦ ((row_iff hr hn a i).mp (ma h)).trans
    ((row_iff hr hn b i).mp (mb h)).symm

def primary (n : ℕ) : Probe n := univ.filter fun i ↦ i.val < n-4

theorem design (hk : 0<k) (kr : k≤r) :
    Design r k (primary n) (univ.image (row (k := k) hr hn)) := by
  have inj : Function.Injective (row (k := k) hr hn) := by
    intro x y e
    exact recover hr hn x hk y (row hr hn x) (Subset.refl _) e.subset
      ((row_size hr hn x).symm ▸ kr)
  have members (T) (m : T ∈ univ.image (row (k := k) hr hn)) :
      ∃ x : Message n r k, T = row hr hn x := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact ⟨x,rfl⟩
  constructor
  · let j : Fin n := ⟨n-4,by omega⟩
    have eq : primary n = Iio j := by ext i;simp [primary,Fin.lt_def,j]
    rw [card_compl,Fintype.card_fin,eq,Fin.card_Iio]
    dsimp [j];omega
  · have pos : 0 < volume r k := by unfold volume budget;positivity
    have wide : n ≤ volume r k * alphabet n r k := by
      have := Nat.mod_add_div n (volume r k)
      have := Nat.mod_lt n pos
      rw [alphabet,mul_add,mul_one]
      omega
    rw [card_image_of_injective _ inj,card_univ]
    have c : Fintype.card (Message n r k) = (alphabet n r k)^k := by simp [Message,Row]
    rw [c,← mul_pow]
    exact Nat.pow_le_pow_left wide k
  · intro T h
    obtain ⟨x,rfl⟩ := members T h
    exact row_size hr hn x
  · intro T h
    obtain ⟨x,rfl⟩ := members T h
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,safe hr hn x j⟩
  intro T u V v A ta va size
  obtain ⟨x,rfl⟩ := members T u
  obtain ⟨y,rfl⟩ := members V v
  rw [recover hr hn x hk y A ta va size]

end Evaluation
end LocalChoice
