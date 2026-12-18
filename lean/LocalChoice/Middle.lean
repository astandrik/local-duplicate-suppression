module

public import LocalChoice.Triple

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

variable {n r B : ℕ} {f : Code n B} {a b c t : Fin n} {C : Probe n}

/-- Names completing a probe on which the middle vertex b emits. -/
def fourth (f : Code n B) (b : Fin n) (z : Fin B) (a c : Fin n) : Probe n :=
  univ.filter fun t ↦ t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ f.emit b z {a,b,c,t}

def high (f : Code n B) (r : ℕ) (b : Fin n) (z : Fin B) (a : Fin n) : Probe n :=
  univ.filter fun c ↦ c ≠ a ∧ c ≠ b ∧ r < (fourth f b z a c).card

def secondLists (f : Code n B) (r : ℕ) (b : Fin n) (z : Fin B) : Probe n :=
  firstLists f r b z ∪ (firstLists f r b z).biUnion fun a ↦ cut r (high f r b z a)

def secondBound (r : ℕ) := firstBound r + firstBound r * r

abbrev second (f : Code n B) (r : ℕ) (C : Probe n) := localLists f (secondLists f r) C

theorem second_size (f : Code n B) (r : ℕ) (b : Fin n) (z : Fin B) :
    (secondLists f r b z).card ≤ secondBound r := by
  have small := first_size f r b z
  unfold secondLists secondBound
  refine (card_union_le _ _).trans (Nat.add_le_add small ?_)
  refine (card_biUnion_le_card_mul _ _ r ?_).trans (Nat.mul_le_mul_right r small)
  exact fun _ _ ↦ cut_size _ _

theorem first_sub (i : Fin n) : first f r C i ⊆ second f r C i :=
  subset_union_left

theorem Correct.fourth_bound (hf : Correct f r (fun k ↦ k ≤ 4)) (hc : C.card = r)
    (e : Outside C (second f r C) a b) (ca : c ≠ a) (cb : c ≠ b)
    (miss : c ∉ localLists f (rep f r) C a) :
    (fourth f b (f.label C b) a c).card ≤ r := by
  have no : b ∉ localLists f (rep f r) C a :=
    fun m ↦ e.out (first_sub _ (rep_sub m))
  refine le_trans (card_le_card ?_) (rep_size f r a (f.label C a))
  intro t ht
  obtain ⟨_,ta,tb,tc,win⟩ := mem_filter.mp ht
  by_contra out
  have sz : ({a,b,c,t} : Probe n).card ≤ 4 := by
    simp [e.ne,ca.symm,cb.symm,ta.symm,tb.symm,tc.symm]
  have am : a ∈ ({a,b,c,t} : Probe n) := by simp
  apply hf.exclude hc sz e.stop (by simp) e.start am e.ne.symm win
  apply hf.sole hc e.start sz am
  intro x hx m
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rfl
  · exact (no m).elim
  · exact (miss m).elim
  · exact (out m).elim

theorem Correct.small_middle (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (ab : Outside C (second f r C) a b)
    (bc : Outside C (second f r C) b c) :
    (fourth f b (f.label C b) a c).card ≤ r := by
  have got : a ∈ first f r C b :=
    rep_sub (hf.pair hn (by decide) hc ab.start ab.stop ab.ne
      (fun m ↦ ab.out (first_sub _ (rep_sub m))))
  have bound : (high f r b (f.label C b) a).card ≤ r := by
    refine le_trans (card_le_card ?_) (rep_size f r a (f.label C a))
    intro j hj
    obtain ⟨_,ja,jb,large⟩ := mem_filter.mp hj
    by_contra miss
    exact large.not_ge (hf.fourth_bound hc ab ja jb miss)
  have ok := hf.triangles hn (by decide) hc
  have ac := ok.two (ab.weaken first_sub) (bc.weaken first_sub)
  by_contra! large
  apply bc.out
  apply mem_union.mpr
  refine .inr (mem_biUnion.mpr ⟨a,got,?_⟩)
  rw [cut_keep bound]
  exact mem_filter.mpr ⟨mem_univ _,ac.symm,bc.ne.symm,large⟩

/-- A placement-dependent list of exceptional *outside* names.
The set includes all small fourth-name sets, even for triples not on a cycle. -/
def exceptions (f : Code n B) (r : ℕ) (C : Probe n) : Probe n :=
  C.biUnion fun a ↦ C.biUnion fun b ↦ C.biUnion fun c ↦
    cut r (fourth f b (f.label C b) a c)

def exceptionalBound (r : ℕ) := r * (r * (r * r))

theorem exceptions_size (f : Code n B) (hc : C.card = r) :
    (exceptions f r C).card ≤ exceptionalBound r := by
  unfold exceptions exceptionalBound
  refine (card_biUnion_le_card_mul _ _ (r*(r*r)) ?_).trans (by rw [hc])
  intro a _
  refine (card_biUnion_le_card_mul _ _ (r*r) ?_).trans (by rw [hc])
  intro b _
  refine (card_biUnion_le_card_mul _ _ r ?_).trans (by rw [hc])
  exact fun _ _ ↦ cut_size _ _

theorem Correct.middle_loses (hf : Correct f r (fun k ↦ k ≤ 4)) (hn : 2*r < n)
    (hc : C.card = r) (ab : Outside C (second f r C) a b)
    (bc : Outside C (second f r C) b c) (out : t ∉ C) (good : t ∉ exceptions f r C) :
    ¬ f.emit b (f.label C b) {a,b,c,t} := by
  intro win
  apply good
  refine mem_biUnion.mpr ⟨a,ab.start,mem_biUnion.mpr
    ⟨b,ab.stop,mem_biUnion.mpr ⟨c,bc.stop,?_⟩⟩⟩
  rw [cut_keep (hf.small_middle hn hc ab bc)]
  have neq : ∀ v ∈ C, t ≠ v := fun v m eq ↦ out (eq.symm ▸ m)
  exact mem_filter.mpr ⟨mem_univ _,neq _ ab.start,neq _ ab.stop,neq _ bc.stop,win⟩

end LocalChoice
