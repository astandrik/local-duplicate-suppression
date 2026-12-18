module

public import LocalChoice.Incidence
public import LocalChoice.Count
public import LocalChoice.Upper

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

variable {n r B : ℕ} {f : Code n B} {allow : ℕ → Prop}
  {C : Probe n} {i j k : Fin n}

/-- Winning third names with a fixed other probed address. -/
def third (f : Code n B) (i : Fin n) (z : Fin B) (k : Fin n) : Probe n :=
  univ.filter fun t ↦ t ≠ i ∧ t ≠ k ∧ f.emit i z {i,k,t}

def firstBound (r : ℕ) := r + r*r

def firstLists (f : Code n B) (r : ℕ) (i : Fin n) (z : Fin B) : Probe n :=
  rep f r i z ∪ (rep f r i z).biUnion fun k ↦ cut r (third f i z k)

abbrev first (f : Code n B) (r : ℕ) (C : Probe n) := localLists f (firstLists f r) C

theorem first_size (f : Code n B) (r : ℕ) (i : Fin n) (z : Fin B) :
    (firstLists f r i z).card ≤ firstBound r := by
  unfold firstLists firstBound
  have small := rep_size f r i z
  refine (card_union_le _ _).trans (Nat.add_le_add small ?_)
  refine (card_biUnion_le_card_mul _ _ r ?_).trans (Nat.mul_le_mul_right r small)
  exact fun _ _ ↦ cut_size _ _

theorem rep_sub : localLists f (rep f r) C i ⊆ first f r C i :=
  subset_union_left

theorem Correct.tri_aux (hf : Correct f r allow) (hn : 2*r < n) (ha : allow 3)
    (hc : C.card = r) (ab : Outside C (first f r C) i j)
    (bc : Outside C (first f r C) j k) (ca : Outside C (first f r C) k i) :
    ¬ f.emit i (f.label C i) {i,k,j} := by
  intro win
  have no : i ∉ localLists f (rep f r) C k := fun m ↦ ca.out (rep_sub m)
  have known := hf.pair hn ha hc ca.start ca.stop ca.ne no
  have sub : third f i (f.label C i) k ⊆ localLists f (rep f r) C k := by
    intro t ht
    obtain ⟨_,ti,tk,w⟩ := mem_filter.mp ht
    by_contra miss
    have hs : allow (({i,k,t} : Probe n).card) := by
      rw [three_size ca.ne.symm ti.symm tk.symm]
      exact ha
    have isS : i ∈ ({i,k,t} : Probe n) := by simp
    have ks : k ∈ ({i,k,t} : Probe n) := by simp
    apply hf.exclude hc hs ab.start isS ca.start ks ca.ne.symm w
    apply hf.sole hc ca.start hs ks
    intro v hv m
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (no m).elim
    · rfl
    · exact (miss m).elim
  have size := (card_le_card sub).trans (rep_size f r k (f.label C k))
  apply ab.out
  apply mem_union.mpr
  refine .inr (mem_biUnion.mpr ⟨k,known,?_⟩)
  rw [cut_keep size]
  exact mem_filter.mpr ⟨mem_univ _,ab.ne.symm,bc.ne,win⟩

theorem Correct.triangles (hf : Correct f r allow) (hn : 2*r < n)
    (ha : allow 3) (hc : C.card = r) : NoThree (Outside C (first f r C)) where
  loop _ h := h.ne rfl
  digon e d := d.out (rep_sub (hf.pair hn ha hc e.start e.stop e.ne
    (fun m ↦ e.out (rep_sub m))))
  tri {i j k} ab bc ca := by
    let S : Probe n := {i,k,j}
    have hs : allow S.card := by
      unfold S
      rw [three_size ca.ne.symm ab.ne bc.ne.symm]
      exact ha
    obtain ⟨w,⟨_,hm,win⟩,_⟩ := hf C S hc hs ⟨i,ab.start,by simp [S]⟩
    simp only [S,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact hf.tri_aux hn ha hc ab bc ca win
    · rw [show S = {w,j,i} by ext; simp [S]; tauto] at win
      exact hf.tri_aux hn ha hc ca ab bc win
    · rw [show S = {w,i,k} by ext; simp [S]; tauto] at win
      exact hf.tri_aux hn ha hc bc ca ab win

theorem lower_three (hr : 0 < r) (hn : 2*r < n) (hf : Correct f r allow)
    (ha : allow 3) :
    n ^ exponent r 3 ≤ (2^r * r.factorial * 1 * firstBound r ^ exponent r 3) *
      1 ^ exponent r 3 * B := by
  apply count_to_power hn (exponent_lt hr 3)
  rw [one_mul,mul_one,← placements_card]
  apply count_lists f (firstLists f r) (first_size f r)
  intro C hc
  have eq := mem_placements.mp hc
  exact ⟨eq,lift_witness hr (by decide : 1 ≤ 3) eq
    (fun _ inj hv ↦ ((hf.triangles hn ha eq).pull inj hv).free)⟩

/-- Arbitrary decoders, exactly three probes, finite bounds with explicit constants. -/
theorem three (r : ℕ) (hr : 3 ≤ r) : Three r := by
  have hr' : 0 < r := by omega
  refine ⟨2^r * r.factorial * 1 * firstBound r ^ exponent r 3, ?_, ?_⟩
  · have h := Nat.factorial_pos r
    unfold firstBound
    positivity
  intro n hn
  refine ⟨upper hr' (by decide) (by omega) (fun _ e ↦ le_of_eq e), ?_⟩
  rintro B ⟨_,f,hf⟩
  exact lower_three hr' hn hf rfl

end LocalChoice
