module

public import LocalChoice.OmitOne
public import LocalChoice.Hash

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Near
open Match
variable {I : Type} [Fintype I] {n r B q k p : ℕ}

open Geometry
variable {d : ℕ} {c : Fin n → Vec d}

/-- A finite independent-set certificate for a family of routed records. -/
def Bounded (c : Fin n → Vec d) (r k : ℕ) :=
  ∀ U : Probe n, U.card = k+1 → ∃ T ⊆ U, T.card = r ∧ Intervals.Route c T

theorem independent (rp : 0 < q) (lt : q < r) (rn : r ≤ n)
    (norm : ∀ i, dot (c i) (c i) = 1) (inj : Function.Injective c)
    (bound : Bounded c r k) (works : vectorWorks c r B (fun s ↦ s=n-q)) :
    n ≤ k * 2^B := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  choose Q v data using omission (by omega : 0 < n-q) (by omega) norm inj
  obtain ⟨label,out,ok⟩ := works
  let f (i : Fin n) (z : Fin B) (x : Fin n) : Bit :=
    if i ∈ Q x ∧ out i z (v x) (Q x) = true then 1 else 0
  have miss (i z) : f i z i = 0 := by simp [f,(data i).2.1]
  suffices (univ : Probe n).card ≤ k * 2^B by simpa
  apply ramp univ f miss
  intro U _ count
  obtain ⟨C,sub,hc,u,unitU,top⟩ := bound U count
  refine ⟨C,sub,label u C,?_⟩
  intro x
  obtain ⟨size,_,unitV,rank⟩ := data x
  have e := ok u (v x) unitU unitV C (Q x) hc size top rank
  rw [ite_eq_right (hit_forced hc size lt)] at e
  let P := fun i ↦ i ∈ Q x ∧ out i (label u C i) (v x) (Q x) = true
  have one : (C.filter P).card = 1 := by
    rw [← e]
    congr 1
    ext i
    simp [P,and_assoc]
  change (∑ i ∈ C, if P i then (1 : Bit) else 0) = 1
  rw [sum_boole,one,Nat.cast_one]

theorem arbitrary (hr : 0 < r) (rn : r ≤ n) :
    (∀ c : Fin n → Vec d, vectorWorks c r (hashSize r n) (fun s ↦ n-s < r)) ∧
    (∀ q, 0 < q → q < r → ∀ B, Paper.works n r B (fun s ↦ s=n-q) →
      n-q+1 ≤ (r-q)*2^B) :=
  ⟨fun c ↦ vector_upper (upper hr n) c,fun _ pos lt _ ↦ lower pos lt rn⟩

end Near
end LocalChoice
