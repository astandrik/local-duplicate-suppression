module

public import LocalChoice.Early

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Intervals
open Geometry
variable {n m d h r p B a l : ℕ}

open Match
namespace Frame
variable {R L : ℕ} (F : Frame n (m+R+L) h m)

def late (y : Index h m) := (F.row y.2 y.1.val L)ᶜ

def outside (y : Index h m) := (F.control y)ᶜ

theorem meets_outside {U V : Probe n} (miss : ¬ U ⊆ V) : meet U Vᶜ = 1 := by
  obtain ⟨i,m,nm⟩ := not_subset.mp miss
  exact ite_eq_left ⟨i,mem_inter.mpr ⟨m,mem_compl.mpr nm⟩⟩

theorem misses_outside {U V : Probe n} (sub : U ⊆ V) : meet U Vᶜ = 0 := by
  apply ite_eq_right
  rintro ⟨i,mi⟩
  obtain ⟨m,mc⟩ := mem_inter.mp mi
  exact mem_compl.mp mc (sub m)

theorem before (rp : 0 < R) (wn : m+R+L ≤ n) (i : Fin m) {j : ℕ} (earlier : i.val < j)
    (room : j+L ≤ m+R+L) (u v : Row h m) :
    meet (F.record (i,u)) (F.row v j L)ᶜ = 1 := by
  apply meets_outside
  intro sub
  have inc := ((F.contained u v (a := i.val) (l := R) (by omega) room).mp sub).1
  let k : Fin n := ⟨i.val,by omega⟩
  have mk : k ∈ seg n i.val R := mem_seg.mpr ⟨le_rfl,by dsimp [k]; omega⟩
  exact earlier.not_ge (mem_seg.mp (inc mk)).1

theorem late_full (rp : 0 < R) (le : R ≤ L) (wn : m+R+L ≤ n) :
    Full (difference F.record F.late F.outside) := by
  have ctrl (i j : Fin m) (u v : Row h m) :
      meet (F.record (i,u)) (F.outside (j,v)) = 1 :=
    F.before rp wn i (by omega : i.val < m+R) le_rfl u v
  apply triangular _ _ unit_full
  · intro i j earlier u v
    rw [difference,ctrl,late]
    rw [F.before rp wn i (j := j.val) earlier (by omega),sub_self]
  · intro i u v
    rw [difference,ctrl,late]
    have same : F.record (i,u) ⊆ F.row v i.val L ↔ u=v := by
      apply (F.contained u v (a := i.val) (l := R) (by omega)
        (b := i.val) (e := L) (by omega)).trans
      have sub : seg n i.val R ⊆ seg n i.val L := by
        intro k mk
        obtain ⟨s,t⟩ := mem_seg.mp mk
        exact mem_seg.mpr ⟨s,t.trans_le (Nat.add_le_add_left le _)⟩
      exact and_iff_right sub
    by_cases eq : u=v
    · rw [misses_outside (same.mpr eq), ite_eq_left eq]
      decide
    rw [meets_outside (mt same.mp eq),ite_eq_right eq,sub_self]

include F in
theorem lower_late {c : Fin n → Vec d} (sys : System c h) (rp : 0 < R)
    (le : R ≤ L) (wn : m+R+L ≤ n) (hr : R+h < n) (hl : L+h < n)
    (works : vectorWorks c (R+h) B (fun k ↦ k=n-(L+h))) :
    m^(h+1) ≤ n*B := by
  refine factor works F.record F.late F.outside ?_ ?_ ?_ (F.late_full rp le wn)
  · intro x
    exact ⟨F.count _ (by omega) wn,sys _ _ _ (F.size _).le rp (by omega) hr⟩
  · intro y
    unfold late
    rw [card_compl,Fintype.card_fin,F.count _ (by omega) wn]
    exact ⟨rfl,negate (sys _ _ _ (F.size _).le (by omega) (by omega) hl)⟩
  · intro y
    unfold outside control
    rw [card_compl,Fintype.card_fin,F.count _ le_rfl wn]
    exact ⟨rfl,negate (sys _ _ _ (F.size _).le (by omega) wn hl)⟩

end Frame

end Intervals
end LocalChoice
