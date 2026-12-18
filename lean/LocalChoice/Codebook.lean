module

public import LocalChoice.EvalLimit

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry Polynomial Match
variable {n m d r k s B : ℕ}

open Filter Topology Intervals

/-- Realize the evaluation code and every nonempty small query at once. -/
theorem codebook (hr : 2≤r) (hk : 0<k) (kr : k≤r) (hn : 2*r+6 ≤ n) :
    ∃ (c : Fin n → Vec (r+k)) (F : Finset (Probe n)),
      Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
      Design r k (primary n) F ∧
      (∀ T ∈ F, Route c T) ∧
      (∀ S : Probe n, S.Nonempty → 2*S.card < r+k → Route c S) := by
  have rp : 0<r := by omega
  have rd : r≤r+k-1 := by omega
  have ev := eventually_all.mpr (fun a : Message n r k ↦ comparison_eventually rp hn rd a)
  obtain ⟨e,pos,unique,all⟩ := (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e ∧
      Function.Injective (node (n := n) r e) ∧
      ∀ a : Message n r k, ∀ i ∈ row rp hn a, ∀ j ∉ row rp hn a,
        limitScore r (r+k-1) (poly a) e j < limitScore r (r+k-1) (poly a) e i from
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e from self_mem_nhdsWithin).and
      ((distinct r n).and (ev.filter_mono nhdsWithin_le_nhds))).exists
  let c := cloud r (r+k-1) e (node (n := n) r e)
  have probe (S : Probe n) (live : S.Nonempty) (few : 2*S.card < r+k) : Route c S :=
    ask rp rd pos.ne' unique S live (by omega) (by omega)
  have inj : Function.Injective c := by
    intro i j eq
    by_contra ne
    obtain ⟨u,_,top⟩ := probe {i} (singleton_nonempty _) (by rw [card_singleton];omega)
    have h := top i (mem_singleton_self _) j (by simpa using Ne.symm ne)
    rw [eq] at h
    exact lt_irrefl _ h
  have places (T) (mt : T ∈ univ.image (row (k := k) rp hn)) : Route c T := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp mt
    have size := row_size rp hn a
    apply route rp rd pos.ne' (card_pos.mp (by omega)) (by omega)
      (fit rp hk kr (low hk (a : Message n r k)) e) (-1)
    intro i hi j hj
    rw [exact_score rp rd,exact_score rp rd]
    exact mul_lt_mul_of_pos_left (all a i hi j hj) (sq_pos_of_pos pos)
  have result : ∃ (v : Fin n → Vec (r+k-1+1)) (F : Finset (Probe n)),
      Function.Injective v ∧ (∀ i, dot (v i) (v i) = 1) ∧
      Design r k (primary n) F ∧ (∀ T ∈ F, Route v T) ∧
      (∀ S : Probe n, S.Nonempty → 2*S.card < r+k → Route v S) :=
    ⟨c,_,inj,fun _ ↦ norm _ _ _ _,design rp hn hk kr,places,probe⟩
  rwa [Nat.sub_add_cancel (show 1 ≤ r+k by omega)] at result

end Evaluation
end LocalChoice
