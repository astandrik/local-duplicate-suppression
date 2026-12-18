module

public import LocalChoice.Perturb

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LocalChoice

namespace Groups
open Geometry Match Topology Filter

variable {n r p t m : ℕ} (L : Layout n r p t m)

def point (a : ℝ) (i : Fin n) := ((L.root i).val:ℝ) + if L.extra i then a else 0
def query (x : Row t m) := functional t (separator (L.base x))

theorem base_score (x : Row t m) (a : ℝ) :
    dot (query L x) (liftPoint t a) = (height t a)⁻¹ * (separator (L.base x)).eval a :=
  at_point a (separator_deg (L.base_size x).le)

theorem strict_before (x : Row t m) : Top (curve t (point L 0)) (query L x) (L.place x) := by
  intro i hi j hj
  have mi := (L.place_mem x i).mp hi
  have mj := mt (L.place_mem x j).mpr hj
  simp only [curve,point,ite_self,add_zero,base_score,separator_zero mi,mul_zero]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (height_pos _ _)) (separator_neg mj)

theorem strict_after (a : ℝ) (pos : 0 < a) (small : a < 1) (x : Row t m) :
    Top (curve t (point L a)) (query L x) (L.ask x) := by
  intro i hi j hj
  obtain ⟨mem,fix⟩ := (L.ask_mem x i).mp hi
  have mi := (L.place_mem x i).mp mem
  have unchanged : point L a i = ((L.root i).val:ℝ) := by simp [point,fix]
  have gap : ∀ z ∈ L.base x, point L a j ≠ (z.val:ℝ) := by
    intro z hz
    by_cases side : L.extra j
    · rw [point,ite_eq_left side]
      rcases le_or_gt z.val (L.root j).val with le|gt
      · have h : (z.val:ℝ) ≤ (L.root j).val := by exact_mod_cast le
        linarith
      · have h : ((L.root j).val:ℝ)+1 ≤ z.val := by exact_mod_cast gt
        linarith
    · have no : L.root j ∉ L.base x :=
        fun m ↦ hj ((L.ask_mem x j).mpr ⟨(L.place_mem x j).mpr m,side⟩)
      have diff : (L.root j).val ≠ z.val := fun eq ↦ no ((Fin.ext eq).symm ▸ hz)
      simpa [point,side] using diff
  unfold curve
  rw [base_score,base_score,unchanged,separator_zero mi,mul_zero]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (height_pos _ _)) (negative_off gap)

theorem both :
    ∃ s : Fin n → ℝ, Function.Injective s ∧
      (∀ x, Top (curve t s) (query L x) (L.place x)) ∧
      (∀ x, Top (curve t s) (query L x) (L.ask x)) := by
  have cont (i) : Continuous (fun a ↦ point L a i) := by
    by_cases h : L.extra i <;> simp [point,h] <;> fun_prop
  have stable := open_routes (query L) L.place (point L) cont (strict_before L)
  have better : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < 1 ∧
      ∀ x, Top (curve t (point L a)) (query L x) (L.place x) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
      stable.filter_mono nhdsWithin_le_nhds] with a ha ha' s
    exact ⟨ha,ha',s⟩
  obtain ⟨a,hpos,hsmall,hits⟩ := better.exists
  let f := shiftAll (point L a)
  have contf (i) : Continuous (fun b ↦ f b i) := by
    unfold f shiftAll
    fun_prop
  have fzero : f 0 = point L a := by funext i; simp [f,shiftAll]
  have keep := open_routes (query L) L.place f contf (by rwa [fzero])
  have keep' := open_routes (query L) L.ask f contf (by
    rw [fzero]; exact strict_after L a hpos hsmall)
  obtain ⟨b,inj,h,h'⟩ := ((distinct_near (point L a)).and
    ((keep.and keep').filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨f b, inj,h,h'⟩

theorem realize (hn : r < n) (pr : p ≤ r) (tp : t ≤ p) (pos : 0 < t) :
    ∃ c : Fin n → Vec (2*t), Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
      (∀ x, ∃ u, dot u u = 1 ∧ Top c u (L.place x)) ∧
      ∀ x, ∃ q, dot q q = 1 ∧ Top c q (L.ask x) := by
  obtain ⟨s,inj,recTop,probeTop⟩ := both L
  have more : 1 < n := by omega
  obtain ⟨c,norm,go⟩ := project_order more (curve t s) (normal t)
    (fun _ ↦ lift_norm _ _) (fun _ ↦ normal_dot _ _) (strict_single pos inj)
  have distinct : Function.Injective c := by
    intro i j eq
    by_contra ne
    obtain ⟨q,_,win⟩ := go {i} (singleton_nonempty _) (by simpa) (strict_single pos inj i)
    have lt := win i (mem_singleton_self _) j (by simpa using Ne.symm ne)
    rw [eq] at lt
    exact lt_irrefl _ lt
  refine ⟨c,distinct,norm,?_,?_⟩
  · intro x
    exact go _ (card_pos.mp (by rw [L.place_size];omega))
      (by rw [L.place_size];omega) ⟨_,recTop x⟩
  · intro x
    exact go _ (card_pos.mp (by rw [L.ask_size];omega))
      (by rw [L.ask_size];omega) ⟨_,probeTop x⟩

theorem vector_grid (hn : r < n) (pr : p ≤ r) (tp : t ≤ p) (pos : 0 < t)
    (ev : 2 ∣ m) (space : r*m ≤ n) :
    ∃ c : Fin n → Vec (2*t), Function.Injective c ∧ (∀ i, dot (c i) (c i) = 1) ∧
      ∀ B, vectorWorks c r B (fun k ↦ k=p) → m^t ≤ n*B := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r × Fin m) ≤ Fintype.card (Fin n) by simpa)
  let G := make e pos tp pr
  obtain ⟨c,inj,norm,mr,ar⟩ := realize G hn pr tp pos
  exact ⟨c,inj,norm,fun _ feasible ↦ route_lower ev pos G.place G.ask
    G.place_size G.ask_size mr ar G.hit feasible⟩

end Groups
end LocalChoice
