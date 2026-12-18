module

public import LocalChoice.EvalCharge

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Evaluation
open Geometry
variable {n k r m d B : ℕ}

open Squares Refined
variable {F : Finset (Probe n)} {U : Probe n} {l : ℕ} {p b : ℕ}

theorem paired (f : Code n b) (ok : Correct f r (fun k ↦ k≤2))
    {C : Probe n} (eq : C.card = r) (hr : 0<r) :
    ∃ i ∈ C, exponent r 2 ≤ ((rep f r i (f.label C i) ∩ C).erase i).card := by
  refine lift_witness hr (by decide : 1 ≤ 2) eq (L := localLists f (rep f r) C) ?_
  intro v inj mem
  apply Pair.two
  intro i j miss out
  have ne := inj.ne miss.1
  let S : Probe n := {v i, v j}
  have size : S.card ≤ 2 := by simp [S,ne]
  have a := ok.sole eq (mem i) size (show v i ∈ S by simp [S]) (by
    intro k mk inR
    simp only [S,mem_insert,mem_singleton] at mk
    exact mk.resolve_right (fun e ↦ miss.2 (e ▸ inR)))
  apply ok.exclude eq size (mem i) (by simp [S]) (mem j) (by simp [S]) ne a
  apply ok.sole eq (mem j) size (by simp [S])
  intro k mk inR
  simp only [S,mem_insert,mem_singleton] at mk
  exact mk.resolve_left (fun e ↦ out.2 (e ▸ inR))

theorem list (lv : Design r l U F) (hn : 2*r < n) (hr : 0<r) (kind : p=2 ∨ p=3)
    (f : Code n b) (ok : Correct f r (fun k ↦ k≤p)) :
    ∃ L : Lists n b, (∀ i a, (L i a).card ≤ firstBound r) ∧
      ∀ C ∈ F, ∃ i ∈ C, exponent r p ≤ ((L i (f.label C i) ∩ C).erase i).card := by
  rcases kind with rfl|rfl
  · exact ⟨rep f r,fun i a ↦ (rep_size _ _ i a).trans (Nat.le_add_right _ _),
      fun C m ↦ paired f ok (lv.size _ m) hr⟩
  refine ⟨firstLists f r,first_size f r,?_⟩
  intro C m
  have size := lv.size _ m
  exact lift_witness hr (by decide : 1≤3) size
    (fun _ inj hv ↦ ((ok.triangles hn le_rfl size).pull inj hv).free)

theorem few (lv : Design r l U F) (hn : 2*r < n) (lr : l≤r) (room : exponent r p+1≤l) (kind : p=2 ∨ p=3)
    (lab : Probe n → Fin n → Fin B) (out : Fin n → Fin B → Probe n → Bool)
    (ok : ∀ T ∈ F, ∀ S : Probe n, S.card ≤ p →
      ((T ∩ S).filter fun i ↦ out i (lab T i) S = true).card =
        if T ∩ S = ∅ then 0 else 1) :
    n^exponent r p ≤ ((volume r l)^l * firstBound r ^ exponent r p) * B := by
  obtain ⟨b,f,enc,_,correct,check⟩ := fallback F lab out ok r
  obtain ⟨L,bound,w⟩ := list lv hn (by omega) kind f correct
  let H := exponent r p
  let Q := fun i y ↦ L i (enc y)
  have packed : F.card ≤ n*(B*(firstBound r^H*((1*1)^(H-H)*n^(l-1-H)))) := by
    have e := restricted_count lv (P := F) (Subset.refl _) lr room (t := H) le_rfl
      lab Q Q (fun i y ↦ bound _ _) (fun i y ↦ bound _ _)
    simp only [H,Nat.sub_self,pow_zero] at e ⊢
    apply e
    intro T m
    obtain ⟨i,mi,many⟩ := w T m
    rw [check _ m] at many
    exact ⟨i,mi,two_mem (lv.size _ m) mi le_rfl (Subset.refl _) many many⟩
  have cap := cancel lv (by omega) room (M := 1) (t := H)
    (k := firstBound r) (d := 1) (m := 1) (B := B)
    (by rw [one_mul];exact packed)
  simpa [H] using cap

end Evaluation
end LocalChoice
