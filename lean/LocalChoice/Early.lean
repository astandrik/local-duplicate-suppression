module

public import LocalChoice.Frame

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

def record (x : Index h m) := F.row x.2 x.1.val R

def early (y : Index h m) := F.row y.2 (y.1.val + R - 1) L

def control (y : Index h m) := F.row y.2 (m+R) L

theorem gap (i : Fin m) {b e} (ord : i.val+R ≤ b) :
    ¬ (seg n i.val R ∩ seg n b e).Nonempty := by
  rintro ⟨j,hj⟩
  obtain ⟨m₁,m₂⟩ := mem_inter.mp hj
  exact ((mem_seg.mp m₁).2.trans_le ord).not_ge (mem_seg.mp m₂).1

theorem meet_as {U V : Probe n} {P : Prop} [Decidable P]
    (e : (U ∩ V).Nonempty ↔ P) :
    meet U V = if P then 1 else 0 := by
  by_cases h : P
  · simp only [meet,ite_eq_left (e.mpr h),ite_eq_left h]
  simp only [meet,ite_eq_right (mt e.mp h),ite_eq_right h]

theorem base (i j : Fin m) (u v : Row h m) :
    meet (F.record (i,u)) (F.control (j,v)) = hit u v := by
  rw [hit_eq]
  apply meet_as
  simp only [record,control]
  rw [F.intersect u v (by omega) le_rfl,or_iff_right (gap i (by omega))]

theorem early_full (rp : 0 < R) (lp : 0 < L) (wn : m+R+L ≤ n) (ev : 2 ∣ m) :
    Full (difference F.record F.early F.control) := by
  apply triangular apart _ (diagonal _ (apart_dot ev))
  · intro i j before u v
    rw [difference,F.base,sub_eq_zero,hit_eq]
    apply meet_as
    simp only [record,early]
    rw [F.intersect u v (by omega) (by omega),or_iff_right (gap i (by omega))]
  · intro i u v
    rw [difference,F.base]
    simp only [record,early]
    have meet_here : (seg n i.val R ∩ seg n (i.val+R-1) L).Nonempty := by
      exact ⟨⟨i.val+R-1,by omega⟩,mem_inter.mpr ⟨mem_seg.mpr (by dsimp; omega),
        mem_seg.mpr (by dsimp; omega)⟩⟩
    have eq : meet (F.row u i.val R) (F.row v (i.val+R-1) L) = 1 :=
      ite_eq_left ((F.intersect u v (by omega) (by omega)).mpr (Or.inl meet_here))
    rw [eq,hit,sub_sub_cancel]

include F in
theorem lower_early {c : Fin n → Vec d} (sys : System c h) (rp : 0 < R)
    (lp : 0 < L) (wn : m+R+L ≤ n) (ev : 2 ∣ m) (hr : R+h < n) (hl : L+h < n)
    (works : vectorWorks c (R+h) B (fun k ↦ k=L+h)) :
    m^(h+1) ≤ n*B := by
  refine factor works F.record F.early F.control ?_ ?_ ?_ (F.early_full rp lp wn ev)
  · intro x
    exact ⟨F.count _ (by omega) wn,sys _ _ _ (F.size _).le rp (by omega) hr⟩
  · intro y
    exact ⟨F.count _ (by omega) wn,sys _ _ _ (F.size _).le lp (by omega) hl⟩
  · intro y
    exact ⟨F.count _ le_rfl wn,sys _ _ _ (F.size _).le lp wn hl⟩

end Frame

end Intervals
end LocalChoice
