module

public import LocalChoice.Kernel

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

variable {r p n : ℕ}

/-- A symbol contains a position and the names at its known positions. -/
abbrev Symbol (D : Relation (Fin r)) (n : ℕ) := Σ i : Fin r, (known D i) → Fin n

def tag (D : Relation (Fin r)) (v : Fin r → Fin n) (i : Fin r) : Symbol D n :=
  ⟨i, fun j ↦ v j⟩

def active (v : Fin r → Fin n) (S : Probe n) : Finset (Fin r) :=
  univ.filter fun j ↦ v j ∈ S

def readSymbol (D : Relation (Fin r)) (z : Symbol D n) (S : Probe n) : Finset (Fin r) :=
  univ.filter fun j ↦ j = z.1 ∨ ∃ h : j ∈ known D z.1, z.2 ⟨j,h⟩ ∈ S

def decideSymbol (D : Relation (Fin r)) (z : Symbol D n) (S : Probe n) : Prop :=
  selected D (readSymbol D z S) z.1

theorem read_tag {D : Relation (Fin r)} (free : ShortFree p D) (hp : 1 ≤ p)
    {v : Fin r → Fin n} {S : Probe n} {i : Fin r} (hi : v i ∈ S) :
    readSymbol D (tag D v i) S = view D (active v S) i := by
  ext j
  by_cases e : j = i
  · subst j
    simp [readSymbol, tag, view, active, hi, free.irrefl hp]
  · simp [readSymbol, tag, view, active, e, and_comm]

theorem symbol_count {D : Relation (Fin r)} (hn : 0 < n)
    (lim : ∀ i, (known D i).card ≤ exponent r p) :
    Fintype.card (Symbol D n) ≤ r * n ^ exponent r p := by
  rw [Fintype.card_sigma]
  have h (i : Fin r) (_ : i ∈ univ) :
      Fintype.card (↥(known D i) → Fin n) ≤ n ^ exponent r p := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right hn (lim i)
  simpa using sum_le_sum h

theorem upper (hr : 0 < r) (hp : 1 ≤ p) (hn : 0 < n)
    {allow : ℕ → Prop} (sm : ∀ k, allow k → k ≤ p) :
    ∃ B, Feasible n r B allow ∧ B ≤ r * n ^ exponent r p := by
  obtain ⟨D,free,lim⟩ := realize r p hp
  let B := Fintype.card (Symbol D n)
  let enc : Symbol D n ≃ Fin B := Fintype.equivFin _
  let blank : Symbol D n := ⟨⟨0,hr⟩,fun _ ↦ ⟨0,hn⟩⟩
  let val (C : Probe n) (hc : C.card = r) : Fin r → Fin n :=
    fun j ↦ ((equivFinOfCardEq hc).symm j).val
  let lab (C : Probe n) (x : Fin n) :=
    if hc : C.card = r then
      if hx : x ∈ C then enc (tag D (val C hc) (equivFinOfCardEq hc ⟨x,hx⟩))
      else enc blank
    else enc blank
  let f : Code n B := ⟨lab, fun _ z S ↦ decideSymbol D (enc.symm z) S⟩
  refine ⟨B,⟨Fintype.card_pos_iff.mpr ⟨blank⟩,f,?_⟩,symbol_count hn lim⟩
  intro C S hc hs hit
  let v := val C hc
  let e := equivFinOfCardEq hc
  have hv (i) : v i ∈ C := (e.symm i).property
  have inj : Function.Injective v := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  have back (x) (hx : x ∈ C) : v (e ⟨x,hx⟩) = x :=
    congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
  have code (i) : f.label C (v i) = enc (tag D v i) := by
    change lab C (v i) = _
    rw [show lab C (v i) = enc (tag D v (e ⟨v i,hv i⟩)) by
      simp only [lab,dite_eq_left hc,dite_eq_left (hv i)]
      rfl]
    rw [show e ⟨v i,hv i⟩ = i from e.apply_symm_apply i]
  have seen (i) : i ∈ active v S ↔ v i ∈ S := by simp [active]
  have obs (i) : Wins f C S (v i) ↔ i ∈ active v S ∧ selected D (active v S) i := by
    rw [Wins,code]
    change _ ∧ _ ∧ decideSymbol D (enc.symm (enc (tag D v i))) S ↔ _
    rw [enc.symm_apply_apply,seen]
    simp only [hv, true_and]
    by_cases ok : v i ∈ S
    · rw [decideSymbol, read_tag free hp ok]
      exact and_congr_right fun _ ↦ selected_view D (active v S) i
    · simp [ok]
  have card : (active v S).card ≤ S.card :=
    card_le_card_of_injOn v (fun i hi ↦ (seen i).mp hi) inj.injOn
  obtain ⟨x,hx,hsx⟩ := hit
  have live : (active v S).Nonempty :=
    ⟨e ⟨x,hx⟩,(seen _).mpr (by rwa [back])⟩
  obtain ⟨i,hi,uniq⟩ := selected_unique free (card.trans (sm _ hs)) live
  refine ⟨v i,(obs i).mpr hi,fun y hy ↦ ?_⟩
  let j := e ⟨y,hy.1⟩
  have hj : v j = y := back _ _
  have hwin : Wins f C S (v j) := hj.symm ▸ hy
  exact hj.symm.trans (congrArg v (uniq j ((obs j).mp hwin)))

end LocalChoice
