module

public import LocalChoice.TransScheme
public import LocalChoice.Transfer

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Transversal
open Geometry Match Regular
variable {n m d r s p B : ℕ}

open Evaluation

def overheadCost (r s : ℕ) := charge r s r * (r*r * Extension.overhead r)

theorem cost_positive (r s) (hr : 0<r) : 0 < overheadCost r s := by
  have h := positive r s r hr
  unfold overheadCost Extension.overhead
  positivity

theorem count (e : Slot n r ≃ Fin n) (hn : 8*r≤n)
    (sel : p=2 ∨ p=3 ∨ p=4) (pr : p<r)
    (works : informed (book e) r p B (margin n r)) :
    n^(rate r p) ≤ overheadCost r p * loss n p (rate r p) * B := by
  have rp : 0<r := by omega
  obtain ⟨U,lv⟩ := design e rp hn
  obtain ⟨f,ok⟩ := scheme e hn (by omega) pr.le works
  obtain ⟨g,good,_⟩ := Extension.extend ok (by omega) (by omega)
  let out := fun i z S ↦ decide (g.emit i z S)
  have act (T) (m : T ∈ F e) (S : Probe n) (small : S.card ≤ p) :
      ((T ∩ S).filter fun i ↦ out i (g.label T i) S = true).card =
        if T ∩ S = ∅ then 0 else 1 := by
    refine Eq.trans ?_ ((Paper.winners_card g T S).mpr (good T m S small))
    congr 1
  have packed : n^(rate r p) ≤ charge r p r * loss n p (rate r p) *
      (B*(r*r)*Extension.overhead r) := by
    have enough : exponent r p+1 ≤ r := exponent_lt rp _
    by_cases eq : p=4
    · subst p
      rw [rate_eq rp sel,charge,ite_eq_left rfl,loss,ite_eq_left rfl]
      exact Evaluation.four lv (by omega) pr le_rfl enough _ out act
    rw [charge,ite_eq_right eq,loss,ite_eq_right eq,mul_one,rate_eq rp sel]
    exact Evaluation.few lv (by omega) le_rfl enough (by omega) _ out act
  exact packed.trans_eq (by unfold overheadCost;ring)

/-- The same regular polygons enforce the strong-observation lower bounds
for all applicable small probe sizes and the entire middle range. -/
theorem together (hr : 2≤r) (hn : 8*r≤n) (hd : 2*r≤d) :
    ∃ c : Fin n → Vec d, Function.Injective c ∧ (∀ i, dot (c i) (c i)=1) ∧
      (∀ s, (s=2 ∨ s=3 ∨ s=4) → s<r → ∀ B,
        informed c r s B (margin n r) →
          n^(rate r s) ≤ overheadCost r s * loss n s (rate r s) * B) ∧
      (∀ s, r≤s → s+r≤n → ∀ B, informed c r s B (margin n r) →
        n^(r-1) ≤ (4*r)^r * r^2 * B) := by
  have rp : 0<r := by omega
  let e := names n rp
  let c (i) := padTo hd (book e i)
  have inj : Function.Injective c := by
    intro i j eq
    apply book_injective e (by omega)
    funext x
    have h := congrFun eq ((Fin.castLEEmb hd) x)
    unfold c padTo at h
    rwa [(Fin.castLEEmb hd).injective.extend_apply,
      (Fin.castLEEmb hd).injective.extend_apply] at h
  refine ⟨c,inj,fun i ↦ by simp [c,pad_dot,book_norm],?_,?_⟩
  · intro p sel pr B works
    exact count e hn sel pr (padded hd works)
  intro p rp' pn B works
  exact long_range e rp le_rfl hn rp' pn (padded hd works)

end Transversal
end LocalChoice
