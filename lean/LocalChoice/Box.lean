module

public import LocalChoice.ArcTests

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Regular
open Geometry Real
variable {n N a l i t r s m d B : ℕ}

open Match Intervals
variable {p : ℕ}

theorem out (e : Slot n t ≃ Fin n) (r p : ℕ) (late : Bool) (y : Test t m)
    (j : Fin t) (k : Fin (sides n j)) :
    e ⟨j,k⟩ ∉ toggled e r p late y ↔
      if late then start r late y j ≤ k.val ∧ k.val < start r late y j + quota p j
      else ¬(start r late y j ≤ k.val ∧ k.val < start r late y j + quota p j) := by
  cases late <;> simp [toggled,window_mem]

theorem misses_iff (e : Slot n t ≃ Fin n) (r p : ℕ) (late : Bool)
    (x : Row t m) (y : Test t m) :
    ¬(placed e r x ∩ toggled e r p late y).Nonempty ↔
      ∀ i, Misses (sides n i) (quota r i) (quota p i) (x i).val (start r late y i) late := by
  constructor
  · intro dis j k mk
    apply (out e r p late y j k).mp
    intro u
    exact dis ⟨_,mem_inter.mpr ⟨(window_mem e _ _).mpr mk,u⟩⟩
  intro all
  rintro ⟨v,mv⟩
  obtain ⟨⟨j,k⟩,rfl⟩ := e.surjective v
  obtain ⟨mx,my⟩ := mem_inter.mp mv
  apply (out e r p late y j k).mpr _ my
  exact all j k ((window_mem e _ _).mp mx)

theorem independent (e : Slot n t ≃ Fin n) (ht : 0<t)
    (tr : t ≤ r) (tp : t ≤ p) (late : Bool) (le : late = true → r ≤ p)
    (space : ∀ j : Fin t, m + quota r j + quota p j ≤ sides n j+1) :
    Independent (placed (m := m) e r) (toggled (m := m) e r p late) := by
  let f (x y : Row t m) (i : Fin t) :=
    sign (sides n i) (quota r i) (quota p i) late (x i) (y i)
  apply corners ht _ _ f
  · intro x y z
    exact miss_product _ (misses_iff e r p late x (y,z))
  · intro x y j before
    exact earlier _ (x j) (y j) before (qpos tr j) (space j)
  · intro x j
    exact main_entry _ (x j) (qpos tr j) (qpos tp j)
      (fun h ↦ qmono (le h) j) (space j)

def testVector (n r p : ℕ) (late : Bool) (y : Test t m) :=
  if late then (-1 : ℝ) • aim n p (start r late y) else aim n p (start r late y)

theorem box (e : Slot n t ≃ Fin n) (ht : 0<t) (tr : t ≤ r)
    (rn : 2*r ≤ n) (tp : t ≤ p) (pn : 2*p ≤ n) (late : Bool)
    (le : late = true → r ≤ p)
    (space : ∀ j : Fin t, m + quota r j + quota p j ≤ sides n j+1)
    (works : informed (book e) r (if late then n-p else p) B (margin n t)) :
    m^t ≤ n * (B*(r*r)) := by
  have rroom (x : Row t m) : Inside n r (fun j ↦ (x j).val) := by
    intro j
    have := space j
    have := (x j).isLt
    dsimp
    omega
  have qroom (y : Test t m) : Inside n p (start r late y) :=
    fun j ↦ room _ _ _ (qpos tr j) (space j)
  have count : Fintype.card (Row t m) = m^t := by simp [Row]
  rw [← count]
  apply observed (by omega) works (placed e r) (toggled e r p late)
    (fun x ↦ aim n r (fun j ↦ (x j).val)) (testVector n r p late)
    _ _ (scores (book e) (aim n r (0 : Fin t → ℕ)))
    (fun x ↦ same_scores e tr (rroom x))
    (fun i z ↦ projection n r 0 (e.symm i).1 z.val)
    (fun x i mi ↦ offset e ht mi)
    (independent e ht tr tp late le space)
  · intro x
    exact ⟨window_size e ht (rroom x),aim_norm ht tr rn _,window_gap e ht tr rn (rroom x)⟩
  intro y
  have good := window_gap e ht tp pn (qroom y)
  have length := window_size e ht (qroom y)
  have norm := aim_norm ht tp pn (start r late y)
  unfold toggled testVector
  split
  · rw [card_compl,Fintype.card_fin,length,mul_left,mul_right,norm]
    exact ⟨rfl,by norm_num,good.flip⟩
  exact ⟨length,norm,good⟩

end Regular
end LocalChoice
