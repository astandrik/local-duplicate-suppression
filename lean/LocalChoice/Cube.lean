module

public import LocalChoice.Graph

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Cube

variable {α : Type}

/-- Tables are bits indexed by any finite set. -/
abbrev Table (α : Type) := α → Prop

def Diff (x y : Table α) (i : α) : Prop :=
  x i ≠ y i ∧ ∀ j, i ≠ j → x j = y j

theorem Diff.symm {x y : Table α} {i : α} (h : Diff x y i) : Diff y x i :=
  ⟨h.1.symm,fun j ne ↦ (h.2 j ne).symm⟩

variable [Fintype α]

def dirs (A : Finset (Table α)) (x : Table α) : Finset α :=
  univ.filter fun i ↦ ∃ y ∈ A, Diff x y i

theorem mem_dirs {A : Finset (Table α)} {x : Table α} {i : α} :
    i ∈ dirs A x ↔ ∃ y ∈ A, Diff x y i := by simp [dirs]

theorem slice_degree {k : ℕ} {A : Finset (Table α)} (P : Table α → Prop) [DecidablePred P]
    (i : α) (invar : ∀ x y : Table α, x i = y i → P x → P y)
    (deg : ∀ x ∈ A, k+1 ≤ (dirs A x).card) :
    ∀ x ∈ A.filter P, k ≤ (dirs (A.filter P) x).card := by
  intro x hx
  obtain ⟨inA,mem⟩ := mem_filter.mp hx
  have inc : (dirs A x).erase i ⊆ dirs (A.filter P) x := by
    intro j hj
    obtain ⟨ne,hit⟩ := mem_erase.mp hj
    obtain ⟨y,hy,edge⟩ := mem_dirs.mp hit
    exact mem_dirs.mpr ⟨y,mem_filter.mpr ⟨hy,invar _ _ (edge.2 i ne) mem⟩,edge⟩
  apply le_trans _ (card_le_card inc)
  have h := deg x inA
  by_cases m : i ∈ dirs A x
  · rw [card_erase_of_mem m]; omega
  · rw [erase_eq_of_notMem m]; omega

/-- Minimum cube degree k needs at least 2^k distinct bitstrings. -/
theorem size_of_degree (k : ℕ) (A : Finset (Table α)) (ne : A.Nonempty)
    (deg : ∀ x ∈ A, k ≤ (dirs A x).card) : 2^k ≤ A.card := by
  induction k generalizing A with
  | zero => simpa using card_pos.mpr ne
  | succ k ih =>
    obtain ⟨x,hx⟩ := ne
    have pos : 0 < (dirs A x).card := lt_of_lt_of_le (Nat.succ_pos _) (deg x hx)
    obtain ⟨i,hi⟩ := card_pos.mp pos
    obtain ⟨y,hy,edge⟩ := mem_dirs.mp hi
    let P : Table α → Prop := fun z ↦ x i = z i
    have a : (A.filter P).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have b : (A.filter fun z ↦ ¬P z).Nonempty := ⟨y,mem_filter.mpr ⟨hy,edge.1⟩⟩
    have left := ih _ a (slice_degree P i (fun _ _ eq h ↦ h.trans eq) deg)
    have right := ih _ b (slice_degree (fun z ↦ ¬P z) i
      (fun _ _ eq h he ↦ h (he.trans eq.symm)) deg)
    rw [pow_succ, Nat.mul_two, ← card_filter_add_card_filter_not (s := A) P]
    exact Nat.add_le_add left right

theorem low_degree (A : Finset (Table α)) (ne : A.Nonempty) :
    ∃ x ∈ A, (dirs A x).card ≤ Nat.log 2 A.card := by
  by_contra! h
  have big := size_of_degree (Nat.log 2 A.card + 1) A ne (fun x m ↦ h x m)
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) A.card).not_ge big

def Covers (A : Finset (Table α)) (L : Table α → Finset α) : Prop :=
  (∀ x, (L x).card ≤ Nat.log 2 A.card) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ i, Diff x y i → i ∈ L x ∨ i ∈ L y

theorem cover_exists (A : Finset (Table α)) : ∃ L, Covers A L := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨x,hx,small⟩ := low_degree A ne
      obtain ⟨L,lim,cov⟩ := ih _ (erase_ssubset hx)
      let M := fun y ↦ if y = x then dirs A x else L y
      refine ⟨M, ?_, ?_⟩
      · intro y
        unfold M
        split
        · exact small
        · exact (lim y).trans (Nat.log_mono_right (card_le_card (erase_subset x A)))
      intro a ha b hb i edge
      by_cases ax : a = x
      · subst a
        exact Or.inl (by simpa [M] using (mem_dirs.mpr ⟨b,hb,edge⟩ : i ∈ dirs A x))
      by_cases bx : b = x
      · subst b
        exact Or.inr (by simpa [M] using (mem_dirs.mpr ⟨a,ha,edge.symm⟩ : i ∈ dirs A x))
      simpa [M,ax,bx] using cov a (mem_erase.mpr ⟨ax,ha⟩) b (mem_erase.mpr ⟨bx,hb⟩) i edge
    exact ⟨fun _ ↦ ∅,fun _ ↦ by simp, fun x hx ↦ (ne ⟨x,hx⟩).elim⟩

def charged (A : Finset (Table α)) := (cover_exists A).choose

theorem charged_spec (A : Finset (Table α)) : Covers A (charged A) :=
  (cover_exists A).choose_spec

end Cube
end LocalChoice
