module

public import LocalChoice.Pad
public import LocalChoice.Moment

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Geometry

variable {n r p d B : ℕ} {c : Fin n → Vec d} {legal : ℕ → Prop}

/-- The stored label may depend on the record vector and its routed placement.
At query time the record vector is not available. The entire query vector is. -/
def vectorWorks (c : Fin n → Vec d) (r B : ℕ) (legal : ℕ → Prop) : Prop :=
  ∃ label : Vec d → Probe n → Fin n → Fin B,
  ∃ report : Fin n → Fin B → Vec d → Probe n → Bool,
  ∀ u q, dot u u = 1 → dot q q = 1 →
  ∀ C S : Probe n, C.card = r → legal S.card → Top c u C → Top c q S →
    ((C ∩ S).filter fun i ↦ report i (label u C i) q S = true).card =
      if C ∩ S = ∅ then 0 else 1

theorem vector_upper (f : Paper.works n r B legal) (c : Fin n → Vec d) :
    vectorWorks c r B legal := by
  obtain ⟨l,a,ok⟩ := f
  exact ⟨fun _ ↦ l,fun i z _ ↦ a i z,fun _ _ _ _ C S h g _ _ ↦ ok C S h g⟩

def canonical (u : Universal c r) (T : Probe n) : Vec d :=
  if h : T.Nonempty ∧ T.card ≤ r then (u.route T h.1 h.2).choose else 0

theorem canonical_spec (u : Universal c r) {T : Probe n} (pos : T.Nonempty)
    (cap : T.card ≤ r) : dot (canonical u T) (canonical u T) = 1 ∧
      Top c (canonical u T) T := by
  unfold canonical
  rw [dite_eq_left (show T.Nonempty ∧ T.card ≤ r from ⟨pos,cap⟩)]
  exact (u.route T pos cap).choose_spec

theorem transfer (u : Universal c r) (hr : 0 < r) (sm : ∀ k, legal k → k ≤ r) :
    vectorWorks c r B legal ↔ Paper.works n r B legal := by
  refine ⟨?_,fun f ↦ vector_upper f c⟩
  rintro ⟨labels,emits,h⟩
  refine ⟨fun C ↦ labels (canonical u C) C,fun i z S ↦ emits i z (canonical u S) S,?_⟩
  intro C S hc hs
  by_cases non : S.Nonempty
  · obtain ⟨a,b⟩ := canonical_spec u (card_pos.mp (hr.trans_eq hc.symm)) hc.le
    obtain ⟨x,y⟩ := canonical_spec u non (sm _ hs)
    exact h _ _ a x C S hc hs b y
  · rw [not_nonempty_iff_eq_empty.mp non]
    simp

/-- One public codebook, fixed before the alphabet and both decision functions. -/
theorem fixed_codebook (hr : 0 < r) (hn : r < n) :
    ∃ c : Fin n → Vec (2*r), Universal c r ∧
      ∀ B legal, (∀ k, legal k → k ≤ r) →
        (vectorWorks c r B legal ↔ Paper.works n r B legal) := by
  obtain ⟨v,hv⟩ := all_routes hr hn
  exact ⟨v,hv,fun _ _ sm ↦ transfer hv hr sm⟩

theorem vector_three (r : ℕ) (hr : 3 ≤ r) :
    let h := r-1-Paper.maxOut r 3
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 2*r < n →
      ∃ c : Fin n → Vec (2*r), Universal c r ∧
        (∃ B, vectorWorks c r B (fun k ↦ k = 3) ∧ B ≤ r*n^h) ∧
        ∀ B, vectorWorks c r B (fun k ↦ k = 3) → n^h ≤ K*B := by
  obtain ⟨K,pos,bounds⟩ := Paper.triples r hr
  refine ⟨K,pos,fun n hn ↦ ?_⟩
  obtain ⟨c,u,h⟩ := fixed_codebook (by omega : 0 < r) (by omega : r < n)
  refine ⟨c,u,?_⟩
  have e (B) := h B (fun k ↦ k = 3) fun _ g ↦ (le_of_eq g).trans hr
  simpa only [e,one_pow,mul_one] using bounds n hn

theorem vector_four (r : ℕ) (hr : 4 ≤ r) :
    let h := r-1-Paper.maxOut r 4
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 2*r+4 < n →
      ∃ c : Fin n → Vec (2*r), Universal c r ∧
        (∃ B, vectorWorks c r B (fun k ↦ k = 4) ∧ B ≤ r*n^h) ∧
        ∀ B, vectorWorks c r B (fun k ↦ k = 4) →
          n^h ≤ K * ((Nat.log 2 n).sqrt + 1)^(h-2) * B := by
  obtain ⟨K,pos,bounds⟩ := Paper.exactly_four r hr
  refine ⟨K,pos,fun n hn ↦ ?_⟩
  obtain ⟨c,u,h⟩ := fixed_codebook (by omega : 0 < r) (by omega : r < n)
  refine ⟨c,u,?_⟩
  have e (B) := h B (fun k ↦ k = 4) fun _ g ↦ (le_of_eq g).trans hr
  simpa only [e] using bounds n hn

end Geometry
end LocalChoice
