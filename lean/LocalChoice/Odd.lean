module

public import LocalChoice.Match

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Near
open Match
variable {I : Type} [Fintype I] {n r B q k p : ℕ}

abbrev Odd (I : Type) [Fintype I] := {w : I → Bit // ∑ i, w i = 1}

def δ (i : I) : I → Bit := fun x ↦ if x=i then 1 else 0

theorem δ_odd (i : I) : ∑ x, δ i x = 1 := by simp [δ]

def rawReply (f : I → Fin B → I → Bit) (i : I) (w : I → Bit) (z : Fin B) :=
  ∑ x, w x * f i z x

def kills (f : I → Fin B → I → Bit) (i : I) (w : Odd I) :=
  ∀ z, rawReply f i w.val z = 0

/-- The odd combinations annihilating one list have density at least 2^(-B).
A unit vector in that list's missing column normalizes the parity. -/
theorem common (f : I → Fin B → I → Bit) (missing : ∀ i z, f i z i = 0) (i : I) :
    Fintype.card (Odd I) ≤ 2^B * (univ.filter (kills f i)).card := by
  let U := univ.filter (kills f i)
  let g := fun w : Odd I ↦ rawReply f i w.val
  let get (y : Fin B → Bit) : Odd I := if h : ∃ w, g w = y then h.choose else ⟨δ i,δ_odd i⟩
  have ok (w : Odd I) : g (get (g w)) = g w := by
    have e : ∃ u, g u = g w := ⟨w,rfl⟩
    rw [show get (g w) = e.choose from dite_eq_left e]
    exact e.choose_spec
  let edit (w : Odd I) : Odd I :=
    ⟨w.val - (get (g w)).val + δ i,by
      simp only [Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib,δ_odd,
        w.property,(get (g w)).property,sub_self,zero_add]⟩
  have fix (w) : edit w ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro z
    have e : rawReply f i (get (g w)).val z = rawReply f i w.val z := congrFun (ok w) z
    have zero : ∑ x, δ i x * f i z x = 0 := by simp [δ,ite_mul,missing]
    simp only [edit,rawReply,Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,sum_add_distrib,
      sum_sub_distrib,zero,add_zero]
    exact sub_eq_zero.mpr e.symm
  let enc (w : Odd I) : (Fin B → Bit) × ↥U := ⟨g w,⟨edit w,fix w⟩⟩
  have inj : Function.Injective enc := by
    intro u v eq
    have h : g u = g v := congrArg Prod.fst eq
    have e : u.val - (get (g u)).val + δ i = v.val - (get (g v)).val + δ i :=
      congrArg (fun z ↦ z.2.val.val) eq
    rw [h] at e
    exact Subtype.ext (sub_left_inj.mp (add_right_cancel e))
  have size := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at size
  simpa only [Bit,ZMod.card] using size

/-- A binary counting form of the ramp share-size obstruction. -/
theorem ramp [Nonempty I] (A : Finset I) (f : I → Fin B → I → Bit) (missing : ∀ i z, f i z i = 0)
    (cover : ∀ S : Finset I, S ⊆ A → S.card = k+1 → ∃ T ⊆ S, ∃ lab : I → Fin B,
      ∀ x, ∑ i ∈ T, f i (lab i) x = 1) :
    A.card ≤ k * 2^B := by
  let i := Classical.arbitrary I
  have : Nonempty (Odd I) := ⟨⟨δ i,δ_odd i⟩⟩
  have few (w : Odd I) : (A.filter fun j ↦ kills f j w).card ≤ k := by
    by_contra! many
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
    obtain ⟨T,ts,lab,hit⟩ := cover S (sub.trans (filter_subset _ _)) card
    have eq : ∑ j ∈ T, rawReply f j w.val (lab j) = 0 :=
      sum_eq_zero fun j hj ↦ (mem_filter.mp (sub (ts hj))).2 _
    unfold rawReply at eq
    rw [sum_comm] at eq
    simp only [← mul_sum,hit,mul_one,w.property] at eq
    exact one_ne_zero eq
  have total := average_count A (kills f) (fun j _ ↦ common f missing j) few
  rw [mul_comm] at total
  exact total

end Near
end LocalChoice
