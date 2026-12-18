import LocalChoice

/- Literal checks for the manuscript. Only the provider on the right of each
   declaration may rely on the development. All quantified types and the
   score, winner, observation and girth definitions below are stated here. -/
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Manuscript

abbrev Vector (d : ℕ) := Fin d → ℝ
abbrev SetOf (n : ℕ) := Finset (Fin n)
variable {n d : ℕ}

def score (x y : Vector d) : ℝ := ∑ j, x j * y j
def ranked (c : Fin n → Vector d) (x : Vector d) (T : SetOf n) :=
  ∀ i ∈ T, ∀ j ∉ T, score x (c j) < score x (c i)

def separated (c : Fin n → Vector d) (γ : ℝ) (x : Vector d) (T : SetOf n) :=
  ∃ z : ℝ, (∀ i ∈ T, z+γ ≤ score x (c i)) ∧
    (∀ j ∉ T, score x (c j) ≤ z-γ)

def exact (n r B : ℕ) (allowed : ℕ → Prop) :=
  ∃ tag : SetOf n → Fin n → Fin B,
  ∃ emit : Fin n → Fin B → SetOf n → Bool,
  ∀ T S : SetOf n, T.card = r → allowed S.card →
    ((T ∩ S).filter fun i ↦ emit i (tag T i) S = true).card =
      if T ∩ S = ∅ then 0 else 1

def basic (c : Fin n → Vector d) (r B : ℕ) (allowed : ℕ → Prop) :=
  ∃ tag : Vector d → SetOf n → Fin n → Fin B,
  ∃ emit : Fin n → Fin B → Vector d → SetOf n → Bool,
  ∀ u v, score u u = 1 → score v v = 1 →
  ∀ T S : SetOf n, T.card = r → allowed S.card → ranked c u T → ranked c v S →
    ((T ∩ S).filter fun i ↦ emit i (tag u T i) v S = true).card =
      if T ∩ S = ∅ then 0 else 1

def extra (c : Fin n → Vector d) (r s B : ℕ) (γ : ℝ) :=
  ∃ tag : Vector d → SetOf n → Fin n → Fin B,
  ∃ advice : Vector d → SetOf n → Fin n → Fin r,
  ∃ emit : Fin n → Fin B → Fin r → ℝ → Multiset ℝ → Vector d → SetOf n → Bool,
  ∀ u v, score u u = 1 → score v v = 1 →
  ∀ T S : SetOf n, T.card = r → S.card = s → separated c γ u T → separated c γ v S →
    ((T ∩ S).filter fun i ↦ emit i (tag u T i) (advice u T i)
      (score u (c i)) (univ.val.map fun j ↦ score u (c j)) v S = true).card =
      if T ∩ S = ∅ then 0 else 1

def avoids (s : ℕ) {r : ℕ} (G : Fin r → Fin r → Prop) : Prop :=
  (∀ i, ¬ G i i) ∧ (∀ i j, G i j → ¬ G j i) ∧
  (∀ i j k, G i j → G j k → ¬ G k i) ∧
  (s = 4 → ∀ i j k l, G i j → G j k → G k l → ¬ G l i)

def largest (r s : ℕ) :=
  Nat.findGreatest (fun m ↦ ∃ G : Fin r → Fin r → Prop, avoids s G ∧
    ∀ i, m ≤ (univ.filter fun j ↦ G i j).card) r

def power (r s : ℕ) := r-1-largest r s

def minimum (n r : ℕ) (p : ℕ → Prop) :=
  if h : ∃ B, exact n r B p then Nat.find h else 0

def exponent (r : ℕ) (p : ℕ → Prop) (h : ℕ) :=
  Tendsto (fun n ↦ Real.log (minimum n r p) / Real.log n) atTop (𝓝 (h:ℝ))

def conjecture (r s : ℕ) :=
  ∀ G : Fin r → Fin r → Prop, avoids s G →
    ∃ i, s * (univ.filter (G i)).card < r

def K (r d : ℕ) := r * (2*(3^(r+d)*(2*(d/2+1)))+(r+1))
def J (r : ℕ) := r+(r*r)
def rate (r s : ℕ) := if s=2 then r/2 else power r s
def loss (n s h : ℕ) := if s=4 then (Nat.sqrt (Nat.log 2 n)+1)^(h-2) else 1
def volume (r k : ℕ) := 4*r*(1+∑ j : Fin k, r^j.val)
def K4 (r k : ℕ) :=
  let W := J r + J r * r
  let cells := W * (W * ((r+1)*(r+1)))
  let price := W + cells * (2*(8*(r+1))) + 1
  let h := power r 4
  volume r k ^ k * (r+1)^(r+r*(r*(r*r))) * W^(min 2 h) * price^(h-2) + 1

def charge (r s k : ℕ) :=
  if s=4 then K4 r k else volume r k ^ k * J r ^ rate r s

def richK (r s : ℕ) := charge r s r * (r*r * 2^(2^J r))

theorem bridge (r s k : ℕ) : charge r s k = LocalChoice.Evaluation.charge r s k := by
  have eq : power r 4 = LocalChoice.exponent r 4 := by
    change r-1-LocalChoice.Paper.maxOut r 4 = _
    rw [LocalChoice.Paper.maxOut_eq r (.inr rfl)]
    rfl
  unfold charge K4
  rw [eq]
  rfl

example : ∀ {n d r : ℕ}, 2≤d → 0<r → 2*r≤n →
    let t := min r (d/2)
    (∀ c : Fin n → Vector d, basic c r (K r d * n^(t-1)) (fun _ ↦ True)) ∧
    (∃ c : Fin n → Vector d, Function.Injective c ∧ (∀ i, score (c i) (c i)=1) ∧
      ∀ s, t≤s → s+r≤n → ∀ B, basic c r B (fun k ↦ k=s) → n^(t-1) ≤ (8*r)^t * B) :=
  @LocalChoice.Geometry.dimension_law

example : ∀ {n t r d : ℕ}, 0<t → t≤r → 2*t≤d → 8*r≤n →
    ∃ c : Fin n → Vector d, Function.Injective c ∧ (∀ i, score (c i) (c i)=1) ∧
      ∀ s, t≤s → s+r≤n → ∀ B, extra c r s B (1/(48*(t:ℝ)*n^2)) →
        n^(t-1) ≤ (4*t)^t * r^2 * B :=
  @LocalChoice.Regular.strong_lower

example : ∀ {n r d : ℕ}, 2≤d → 0<r → 0<n → ∀ (c : Fin n → Vector d)
    (s : ℕ) {g : ℝ}, 0<g → extra c r s (K r d * n^(min r (d/2)-1)) g :=
  @LocalChoice.Regular.strong_upper

example : ∀ {n r : ℕ}, 2≤r → 2*r<n →
    (∃ B, exact n r B (fun s ↦ s=2) ∧ B ≤ r*n^(r/2)) ∧
    (∀ B, exact n r B (fun s ↦ s=2) → n^(r/2) ≤ 2^r*r.factorial*r^(r/2)*B) :=
  @LocalChoice.Pair.pairs

example : ∀ r, 3≤r → ∃ C : ℕ, 0<C ∧ ∀ n, 2*r<n →
    (∃ B, exact n r B (fun s ↦ s=3) ∧ B ≤ r*n^power r 3) ∧
    ∀ B, exact n r B (fun s ↦ s=3) → n^power r 3 ≤ C*1^power r 3*B :=
  @LocalChoice.Paper.triples

def four (r n C : ℕ) (p : ℕ → Prop) :=
  let h := power r 4
  (∃ B, exact n r B p ∧ B ≤ r*n^h) ∧
  ∀ B, exact n r B p → n^h ≤ C*(Nat.sqrt (Nat.log 2 n)+1)^(h-2)*B

example : ∀ r, 4≤r → ∃ C : ℕ, 0<C ∧ ∀ n, 2*r<n → four r n C (fun s ↦ s≤4) :=
  @LocalChoice.Paper.quadruples_sharp

example : ∀ r, 4≤r → ∃ C : ℕ, 0<C ∧ ∀ n, 2*r+4<n → four r n C (fun s ↦ s=4) :=
  @LocalChoice.Paper.exactly_four

example : ∀ r, 3≤r → exponent r (fun s ↦ s=3) (power r 3) :=
  @LocalChoice.Paper.triples_limit

example : ∀ r, 4≤r → exponent r (fun s ↦ s≤4) (power r 4) :=
  @LocalChoice.Paper.quadruples_limit

example : ∀ r, 3≤r → (exponent r (fun s ↦ s=3) (r-1-((r-1)/3)) ↔ conjecture r 3) :=
  @LocalChoice.Paper.triangle_iff

example : ∀ r, 4≤r → (exponent r (fun s ↦ s≤4) (r-1-((r-1)/4)) ↔ conjecture r 4) :=
  @LocalChoice.Paper.four_iff

example : ∀ {n r d : ℕ}, 0<r → r≤n →
    (∀ c : Fin n → Vector d, basic c r (r^r*((Nat.log 2 n+1)*r)) (fun s ↦ n-s<r)) ∧
    (∀ q, 0<q → q<r → ∀ B, exact n r B (fun s ↦ s=n-q) → n-q+1 ≤ (r-q)*2^B) :=
  @LocalChoice.Near.arbitrary

example : ∀ {n r B q k d : ℕ} {c : Fin n → Vector d}, 0<q → q<r → r≤n →
   (∀ i, score (c i) (c i)=1) → Function.Injective c →
   (∀ U : SetOf n, U.card=k+1 → ∃ T ⊆ U, T.card=r ∧
     ∃ u, score u u=1 ∧ ranked c u T) →
   basic c r B (fun s ↦ s=n-q) → n ≤ k*2^B :=
  @LocalChoice.Near.independent

example : ∀ {n : ℕ}, 1<n → ∃ c : Fin n → Vector 4, Function.Injective c ∧
    (∀ i, score (c i) (c i)=1) ∧ ∀ r q B, r<n → q<r → r≤2*q →
      basic c r B (fun s ↦ s=n-q) → n/q ≤ 2^(q*B) :=
  @LocalChoice.Blocks.dim_four

def line (a : Vector 3) (p : ℝ × ℝ) := score a ![p.1,p.2,1] = 0

-- Both planar assumptions are explicit premises. Neither is an axiom.
example {n r k d : ℕ} {P : Fin n → ℝ × ℝ} (inj : Function.Injective P)
    (few : ∀ a : Vector 3, a ≠ 0 → (univ.filter fun i ↦ line a (P i)).card ≤ r)
    (many : ∀ U : SetOf n, U.card = k+1 →
      ∃ a : Vector 3, a ≠ 0 ∧ r ≤ (U.filter fun i ↦ line a (P i)).card)
    (rn : r≤n) (hd : 5≤d) :
    ∃ c : Fin n → Vector d, Function.Injective c ∧ (∀ i, score (c i) (c i)=1) ∧
      ∀ q, 0<q → q<r → ∀ B, basic c r B (fun s ↦ s=n-q) → n ≤ k*2^B :=
  @LocalChoice.Lines.five n r k d P ⟨inj,few,many⟩ rn hd

example : ∀ n r, exact n r 1 (fun s ↦ s=1) := @LocalChoice.Ends.one
example : ∀ n r, exact n r 2 (fun s ↦ s=n) := @LocalChoice.Ends.all
example : ∀ {n r}, 2≤r → r<n → ¬exact n r 1 (fun s ↦ s=n) := @LocalChoice.Ends.no_one

example : ∀ {n r k : ℕ}, 2≤r → 0<k → k≤r → 2*r+6≤n →
    ∃ c : Fin n → Vector (r+k), Function.Injective c ∧ (∀ i, score (c i) (c i)=1) ∧
    ∀ s, (s=2 ∨ s=3 ∨ s=4) → s<r → rate r s + 1 ≤ k → ∀ B,
      basic c r B (fun p ↦ p=s) →
        n^(rate r s) ≤ charge r s k * loss n s (rate r s) * B := by
  simp only [bridge]
  exact @LocalChoice.Evaluation.transfer

example : ∀ r s, (s=2 ∨ s=3 ∨ s=4) → s<r →
    let h := rate r s
    ∃ M : ℕ, 0<M ∧ ∀ n, 2*r+6≤n → ∃ c : Fin n → Vector (r+h+1),
      Function.Injective c ∧ (∀ i, score (c i) (c i)=1) ∧
      (∀ B, basic c r B (fun p ↦ p=s) → n^h ≤ M * loss n s h * B) ∧
      (∃ B, basic c r B (fun p ↦ p=s) ∧ B ≤ r*n^h) :=
  @LocalChoice.Evaluation.reduced

example : ∀ {n : ℕ}, 16 ≤ n →
    (∀ c : Fin n → Vector 9, basic c 5 (K 5 9 * n^3) (fun _ ↦ True)) ∧
    (∃ c : Fin n → Vector 9, Function.Injective c ∧ (∀ i, score (c i) (c i)=1) ∧
      ∀ B, basic c 5 B (fun s ↦ s=3) → n^3 ≤ charge 5 3 4 * B) := by
  simp only [bridge]
  exact @LocalChoice.Boundary.dimension_nine

example : ∀ {n d r : ℕ}, 2≤r → 8*r≤n → 2*r≤d →
    ∃ c : Fin n → Vector d, Function.Injective c ∧ (∀ i, score (c i) (c i)=1) ∧
      (∀ s, (s=2 ∨ s=3 ∨ s=4) → s<r → ∀ B,
       extra c r s B (1/(48*(r:ℝ)*n^2)) →
       n^(rate r s) ≤ richK r s * loss n s (rate r s) * B) ∧
      (∀ s, r≤s → s+r≤n → ∀ B,
       extra c r s B (1/(48*(r:ℝ)*n^2)) → n^(r-1) ≤ (4*r)^r*r^2*B) := by
  simp only [richK,bridge]
  exact @LocalChoice.Transversal.together

example {n r k : ℕ} (hr : 2≤r) (hk : 0<k) (kr : k≤r) (hn : 2*r+6≤n) :
    ∃ (c : Fin n → Vector (r+k)) (F : Finset (SetOf n)), Function.Injective c ∧
    (∀ i, score (c i) (c i)=1) ∧ n^k ≤ (volume r k)^k * F.card ∧
    (∀ T ∈ F, T.card=r) ∧ (∀ T ∈ F, ∀ V ∈ F, ∀ P ⊆ T, P ⊆ V → k≤P.card → T=V) ∧
    (∀ T ∈ F, ∃ u, score u u=1 ∧ ranked c u T) ∧
    (∀ S : SetOf n, S.Nonempty → 2*S.card < r+k → ∃ v, score v v=1 ∧ ranked c v S) := by
  obtain ⟨c,F,inj,norm,design,rec,probes⟩ := @LocalChoice.Evaluation.codebook n r k hr hk kr hn
  exact ⟨c,F,inj,norm,design.many,design.size,design.recover,rec,probes⟩

-- Check the public partial-domain extension with a reconstructed input.
example {n r s B : ℕ} {F : Finset (SetOf n)} {P : SetOf n → Prop}
    (tag : SetOf n → Fin n → Fin B) (answer : Fin n → Fin B → SetOf n → Prop)
    (sz : ∀ T ∈ F, T.card=r)
    (internal : ∀ T ∈ F, ∀ S ⊆ T, S.card≤s → P S)
    (ok : ∀ T ∈ F, ∀ S : SetOf n, S.card≤s → P S →
      (∃ i, i∈T ∧ i∈S) → ∃! i, i∈T ∧ i∈S ∧ answer i (tag T i) S)
    (lo : 2≤s) (hi : s≤4) :
    ∃ (l : SetOf n → Fin n → Fin (B*2^(2^J r)))
      (a : Fin n → Fin (B*2^(2^J r)) → SetOf n → Prop),
      (∀ T ∈ F, ∀ S : SetOf n, S.card≤s → (∃ i, i∈T ∧ i∈S) →
        ∃! i, i∈T ∧ i∈S ∧ a i (l T i) S) ∧
      ∀ T S, P S → ∀ i, a i (l T i) S ↔ answer i (tag T i) S := by
  obtain ⟨g,good,same⟩ := @LocalChoice.Extension.extend n r s B F P
    ⟨tag,answer⟩ ⟨sz,internal,ok⟩ lo hi
  exact ⟨g.label,g.emit,good,same⟩

example {n r : ℕ} (hr : 2≤r) (hn : 8*r≤n) :
    ∃ c : Fin n → Vector (2*r), Function.Injective c ∧ (∀ i, score (c i) (c i)=1) ∧
      (∀ T : SetOf n, T.Nonempty → T.card≤r → ∃ q, score q q=1 ∧ ranked c q T) ∧
      (∀ B allowed, (∀ s, allowed s → s≤r) → (basic c r B allowed ↔ exact n r B allowed)) ∧
      (∀ s, r≤s → s+r≤n → ∀ B, basic c r B (fun j ↦ j=s) → n^(r-1) ≤ (8*r)^r*B) ∧
      (∀ q, 0<q → q<r → ∀ B, basic c r B (fun j ↦ j=n-q) → n-q+1 ≤ (r-q)*2^B) ∧
      ¬ basic c r 1 (fun j ↦ j=n) := by
  obtain ⟨c,inj,u,rest⟩ := @LocalChoice.Boundary.common_book n r hr hn
  exact ⟨c,inj,u.norm,u.route,rest⟩

example {n r : ℕ} (hr : 0<r) (hn : r<n) :
    ∃ c : Fin n → Vector (2*r), (∀ i, score (c i) (c i)=1) ∧
      (∀ T : SetOf n, T.Nonempty → T.card≤r → ∃ q, score q q=1 ∧ ranked c q T) ∧
      ∀ B allowed, (∀ s, allowed s → s≤r) → (basic c r B allowed ↔ exact n r B allowed) := by
  obtain ⟨c,u,rest⟩ := @LocalChoice.Geometry.fixed_codebook n r hr hn
  exact ⟨c,u.norm,u.route,rest⟩

-- Walking hypotheses are checked from fields rather than a black-box graph property.
example {V I E : Type} [Fintype I] (A : Finset V) (q : ℕ)
    (loc : V → I) (tab : V → E → Bool) (adj : V → V → Prop)
    (cell : V → V → E) (touch : E → I → Prop)
    (two : ∀ e, ∃ i j, ∀ x, touch e x → x=i ∨ x=j)
    (ends : ∀ {v w}, adj v w → ∀ i, touch (cell v w) i ↔ i=loc v ∨ i=loc w)
    (flip : ∀ {v w}, adj v w → ∀ e, tab v e ≠ tab w e ↔ e=cell v w)
    (posUnique : ∀ {v w y}, adj v w → adj v y → loc w=loc y → w=y)
    (cellUnique : ∀ {v w y}, adj v w → adj v y → cell v w=cell v y → w=y)
    (pos : 0<q) (live : A.Nonempty) (deg : ∀ v∈A, 8*q ≤ (A.filter (adj v)).card) :
    2^(q*q) ≤ (A.image tab).card := by
  let read (x : E → Bool) := fun e ↦ x e = true
  have hit {v w} (a : adj v w) :
      LocalChoice.Cube.Diff (read (tab v)) (read (tab w)) (cell v w) := by
    constructor
    · have ne := (flip a _).mpr rfl
      unfold read
      cases h : tab v (cell v w) <;> cases k : tab w (cell v w) <;> simp_all
    intro e ne
    have eq : tab v e = tab w e := by
      by_contra no
      exact ne ((flip a e).mp no).symm
    simp [read,eq]
  let G : LocalChoice.Walk.System V I E :=
    ⟨loc,read ∘ tab,adj,cell,touch,two,ends,hit,posUnique,cellUnique⟩
  have bound := @LocalChoice.Walk.System.quadratic V I E G A q _ pos live deg
  have sub : (A.image G.tab).card ≤ (A.image tab).card := by
    change (A.image (read ∘ tab)).card ≤ _
    rw [← image_image]
    exact card_image_le
  exact bound.trans sub

end Manuscript
