module

public import LocalChoice.Codebook

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry
variable {n k r m d B : ℕ}

open Intervals
variable {p : ℕ} {F : Finset (Probe n)} {U : Probe n}

theorem fill (lv : Design r k U F) (hp : p≤4) (S : Probe n) (small : S.card ≤ p) :
    ∃ Q : Probe n, Q.card = p ∧ ∀ T ∈ F, T ∩ Q = T ∩ S := by
  have avail : p-S.card ≤ (Uᶜ \ S).card := by
    rw [card_sdiff,lv.spare]
    have : (S ∩ Uᶜ).card ≤ S.card := card_le_card inter_subset_left
    omega
  obtain ⟨D,sub,c⟩ := exists_subset_card_eq avail
  have dis : Disjoint S D := disjoint_left.mpr
    fun _ m h ↦ (mem_sdiff.mp (sub h)).2 m
  refine ⟨S ∪ D,?_,?_⟩
  · rw [card_union_of_disjoint dis,c];omega
  intro T m
  ext i
  simp only [mem_inter,mem_union]
  exact ⟨fun h ↦ ⟨h.1,h.2.resolve_right fun a ↦
    mem_compl.mp (mem_sdiff.mp (sub a)).1 (lv.contained T m h.1)⟩,
    fun h ↦ ⟨h.1,Or.inl h.2⟩⟩

theorem localize (lv : Design r k U F) (hp : p≤4)
    {c : Fin n → Vec d} (record : ∀ T ∈ F, Route c T)
    (probes : ∀ S : Probe n, S.card = p → Route c S)
    (works : vectorWorks c r B (fun u ↦ u=p)) :
    ∃ (l : Probe n → Fin n → Fin B) (a : Fin n → Fin B → Probe n → Bool),
      ∀ T ∈ F, ∀ S : Probe n, S.card ≤ p →
        ((T ∩ S).filter fun i ↦ a i (l T i) S = true).card =
          if T ∩ S = ∅ then 0 else 1 := by
  obtain ⟨lab,out,ok⟩ := works
  let Q (S : Probe n) := if h : S.card ≤ p then (fill lv hp S h).choose else S
  let x T := if h : T ∈ F then (record T h).choose else 0
  let y (S : Probe n) := if h : S.card = p then (probes S h).choose else 0
  refine ⟨fun T ↦ lab (x T) T,fun i a S ↦ out i a (y (Q S)) (Q S),?_⟩
  intro T m S size
  have cond : (Q S).card = p ∧ ∀ V ∈ F, V ∩ Q S = V ∩ S := by
    unfold Q
    rw [dite_eq_left size]
    exact (fill lv hp S size).choose_spec
  have u : dot (x T) (x T) = 1 ∧ Top c (x T) T := by
    unfold x
    rw [dite_eq_left m]
    exact (record T m).choose_spec
  have v : dot (y (Q S)) (y (Q S)) = 1 ∧ Top c (y (Q S)) (Q S) := by
    unfold y
    rw [dite_eq_left cond.1]
    exact (probes _ cond.1).choose_spec
  rw [← cond.2 T m]
  exact ok _ _ u.1 v.1 T (Q S) (lv.size _ m) cond.1 u.2 v.2

/-- Give irrelevant placements private fallback symbols. Only original symbols
will enter the state count on F, and the table budget remains polynomial. -/
theorem fallback (F : Finset (Probe n))
    (lab : Probe n → Fin n → Fin B) (out : Fin n → Fin B → Probe n → Bool)
    (ok : ∀ T ∈ F, ∀ S : Probe n, S.card ≤ p →
      ((T ∩ S).filter fun i ↦ out i (lab T i) S = true).card =
        if T ∩ S = ∅ then 0 else 1) (r : ℕ) :
    ∃ (b : ℕ) (f : Code n b) (enc : Fin B → Fin b), b ≤ B+n^r ∧
      Correct f r (fun k ↦ k ≤ p) ∧
      ∀ T ∈ F, ∀ i, f.label T i = enc (lab T i) := by
  let Z := Fin B ⊕ ↥(placements n r)
  let e := Fintype.equivFin Z
  let tag (C : Probe n) (i : Fin n) : Z :=
    if C ∈ F then Sum.inl (lab C i) else
      if h : C ∈ placements n r then Sum.inr ⟨C,h⟩ else Sum.inl (lab C i)
  let d (i : Fin n) (a : Z) (S : Probe n) : Prop :=
    Sum.elim (fun z ↦ out i z S = true)
      (fun C ↦ ∃ h : (C.val ∩ S).Nonempty, i=(C.val ∩ S).min' h) a
  let f : Code n (Fintype.card Z) := ⟨fun C i ↦ e (tag C i),
    fun i a ↦ d i (e.symm a)⟩
  refine ⟨_,f,fun y ↦ e (Sum.inl y),?_,?_,?_⟩
  · simp only [Z,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,placements_card]
    exact Nat.add_le_add_left (Nat.choose_le_pow _ _) _
  · intro T S size hs hit
    by_cases used : T ∈ F
    · apply (Paper.winners_card f T S).mp _ hit
      simpa only [f,tag,ite_eq_left used,Equiv.symm_apply_apply,d,Sum.elim_inl]
        using ok T used S hs
    obtain ⟨i,mi,si⟩ := hit
    have live : (T ∩ S).Nonempty := ⟨i,mem_inter.mpr ⟨mi,si⟩⟩
    obtain ⟨inT,inS⟩ := mem_inter.mp (min'_mem _ live)
    simp only [Wins,f,tag,ite_eq_right used,dite_eq_left (mem_placements.mpr size),
      Equiv.symm_apply_apply,d,Sum.elim_inr]
    exact ⟨_,⟨inT,inS,live,rfl⟩,fun _ h ↦ h.2.2.choose_spec⟩
  · intro T mt i
    simp [f,tag,mt]


end Evaluation
end LocalChoice
