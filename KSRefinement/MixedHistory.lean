import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import KSRefinement.Reflection
import KSRefinement.Coarse
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From reflection factorizations to mixed histories, §6

The assumptions here distinguish the analytic cut factorization from the
combinatorics of copying a half, and the geometric grouping of earlier events
from their probability estimates. The result supplies the History field of
a regular restriction without assuming either the recurrence or (R3).
-/
noncomputable section
open MeasureTheory Finset Real Filter Topology
namespace KS.Reflection

/-- Conditional on the separating planes, the two half integrals f and g
factor. A copied half gives the square of its own integral. -/
def Factor (p l r : ℝ) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (f g : X → ℝ),
    Integrable (fun x => f x ^ 2) ν ∧ Integrable (fun x => g x ^ 2) ν ∧
    Integrable (fun x => f x * g x) ν ∧
    p = (∫ x, f x * g x ∂ν) ∧ l = (∫ x, f x ^ 2 ∂ν) ∧ r = (∫ x, g x ^ 2 ∂ν)

theorem Factor.schwarz {p l r : ℝ} (h : Factor p l r) : p^2 ≤ l*r := by
  obtain ⟨X, m, ν, f, g, hf, hg, hfg, rfl, rfl, rfl⟩ := h
  have hq (t : ℝ) : 0 ≤ (∫ x, f x ^ 2 ∂ν) * (t * t) +
      (-2 * (∫ x, f x * g x ∂ν)) * t + (∫ x, g x ^ 2 ∂ν) := by
    rw [show (-2 * (∫ x, f x * g x ∂ν)) * t = (∫ x, f x * g x ∂ν) * (-2*t) by ring,
      ← integral_mul_const, ← integral_mul_const, ← integral_add (hf.mul_const _) (hfg.mul_const _),
      ← integral_add (show Integrable (fun x => f x ^ 2 * (t*t) + f x * g x * (-2*t)) ν from
        (hf.mul_const (t*t)).add (hfg.mul_const (-2*t))) hg]
    exact integral_nonneg fun x => by
      change 0 ≤ f x ^ 2 * (t*t) + f x * g x * (-2*t) + g x ^ 2
      linarith only [sq_nonneg (f x * t - g x)]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

/-- The boundary space may change with the Trotter index. -/
def FactorLimit (p l r : ℝ) : Prop :=
  ∃ a b c : ℕ → ℝ, (∀ k, Factor (a k) (b k) (c k)) ∧
    Tendsto a atTop (𝓝 p) ∧ Tendsto b atTop (𝓝 l) ∧ Tendsto c atTop (𝓝 r)

theorem Factor.limit {p l r : ℝ} (h : Factor p l r) : FactorLimit p l r :=
  ⟨fun _ => p, fun _ => l, fun _ => r, fun _ => h,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

theorem FactorLimit.schwarz {p l r : ℝ} (h : FactorLimit p l r) : p ^ 2 ≤ l * r := by
  obtain ⟨a, b, c, h, ha, hb, hc⟩ := h
  exact le_of_tendsto_of_tendsto' (ha.pow 2) (hb.mul hc) (fun k => (h k).schwarz)

variable {I : Type}

/-- The disagreement graph need not be simple. Its edges can be oriented
independently since a reflection may reverse either ordering of endpoints. -/
structure Faces (I : Type) where
  E : Type
  [finite : Fintype E]
  s : E → I
  t : E → I
  detects : ∀ v : I → Bool, (¬ ∃ b, v = fun _ => b) → ∃ e, v (s e) ≠ v (t e)

attribute [instance] Faces.finite
namespace Faces

variable (G : Faces I)
def edge (v : I → Bool) (e : G.E) : ℕ := if v (G.s e) = v (G.t e) then 0 else 1
def disagreements (v : I → Bool) : ℕ := ∑ e, G.edge v e

/-- A vertex-plane reflection preserves the adjacency graph and interchanges
the endpoints of every edge cut by the two separating planes. -/
structure Cut where
  side : I → Bool
  mirror : Equiv.Perm I
  invol : ∀ i, mirror (mirror i) = i
  flip : ∀ i, side (mirror i) = !(side i)
  perm : Equiv.Perm G.E
  maps : ∀ e, (G.s (perm e) = mirror (G.s e) ∧ G.t (perm e) = mirror (G.t e)) ∨
    (G.s (perm e) = mirror (G.t e) ∧ G.t (perm e) = mirror (G.s e))
  crosses : ∀ e, side (G.s e) ≠ side (G.t e) →
    mirror (G.s e) = G.t e ∧ mirror (G.t e) = G.s e

variable {G} (C : G.Cut) (v : I → Bool)
def Cut.left (i : I) := if C.side i then v i else v (C.mirror i)
def Cut.right (i : I) := if C.side i then v (C.mirror i) else v i

theorem Cut.copies : Copies v (C.left v) (C.right v) := by
  refine ⟨C.mirror, fun i => ?_⟩
  cases h : C.side i <;> simp [Cut.left, Cut.right, h]

theorem Cut.same (e : G.E) (h : C.side (G.s e) = C.side (G.t e)) :
    G.edge (C.left v) e + G.edge (C.right v) e = G.edge v e + G.edge v (C.perm e) := by
  rcases C.maps e with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;>
    cases hc : C.side (G.t e) <;> simp [edge, Cut.left, Cut.right, hs, ht, h, hc, eq_comm, add_comm]

theorem Cut.across (e : G.E) (h : C.side (G.s e) ≠ C.side (G.t e)) :
    G.edge (C.left v) e + G.edge (C.right v) e = 0 := by
  obtain ⟨hs, ht⟩ := C.crosses e h
  cases hx : C.side (G.s e) <;> cases hy : C.side (G.t e) <;>
    simp [edge, Cut.left, Cut.right, hs, ht, hx, hy] at h ⊢

theorem Cut.decrease (e₀ : G.E) (h : C.side (G.s e₀) ≠ C.side (G.t e₀))
    (hv : v (G.s e₀) ≠ v (G.t e₀)) :
    G.disagreements (C.left v) + G.disagreements (C.right v) < 2 * G.disagreements v := by
  have ht : 2 * G.disagreements v = ∑ e, (G.edge v e + G.edge v (C.perm e)) := by
    rw [sum_add_distrib, Equiv.sum_comp, two_mul, disagreements]
  rw [ht, disagreements, disagreements, ← sum_add_distrib]
  refine sum_lt_sum ?_ ⟨e₀, mem_univ _, ?_⟩
  · intro e _
    by_cases he : C.side (G.s e) = C.side (G.t e)
    · exact (C.same v e he).le
    rw [C.across v e he]
    exact Nat.zero_le _
  · rw [C.across v e₀ h, edge, if_neg hv]
    omega

theorem Cut.left_left : C.left (C.left v) = C.left v := by
  funext i
  cases h : C.side i <;> simp [Cut.left, h, C.flip, C.invol]

theorem Cut.right_left : C.right (C.left v) = C.left v := by
  funext i
  cases h : C.side i <;> simp [Cut.left, Cut.right, h, C.flip, C.invol]

theorem Cut.right_right : C.right (C.right v) = C.right v := by
  funext i
  cases h : C.side i <;> simp [Cut.right, h, C.flip, C.invol]

theorem Cut.left_right : C.left (C.right v) = C.right v := by
  funext i
  cases h : C.side i <;> simp [Cut.left, Cut.right, h, C.flip, C.invol]

/-- A single family of half-integrals works for every labeling at the given
cut. Its boundary space and measure may depend on the approximation index.
A constant sequence gives the exact integral representation. -/
structure Cut.Kernel (F : (I → Bool) → ℝ) where
  X : ℕ → Type
  [meas : ∀ k, MeasurableSpace (X k)]
  ν : ∀ k, Measure (X k)
  f : ∀ k, (I → Bool) → X k → ℝ
  integrable : ∀ k w, Integrable (fun x => f k (C.left w) x * f k (C.right w) x) (ν k)
  limit : ∀ w, Tendsto (fun k => ∫ x, f k (C.left w) x * f k (C.right w) x ∂ν k)
    atTop (𝓝 (F w))

attribute [instance] Cut.Kernel.meas

theorem Cut.Kernel.factor {C : G.Cut} {F : (I → Bool) → ℝ} (K : C.Kernel F)
    (w : I → Bool) : FactorLimit (F w) (F (C.left w)) (F (C.right w)) := by
  let p := fun k v => ∫ x, K.f k (C.left v) x * K.f k (C.right v) x ∂K.ν k
  refine ⟨fun k => p k w, fun k => p k (C.left w), fun k => p k (C.right w),
    ?_, K.limit w, K.limit _, K.limit _⟩
  intro k
  refine ⟨K.X k, K.meas k, K.ν k, K.f k (C.left w), K.f k (C.right w), ?_, ?_,
    K.integrable k w, rfl, ?_, ?_⟩
  · simpa only [C.left_left, C.right_left, sq] using K.integrable k (C.left w)
  · simpa only [C.left_right, C.right_right, sq] using K.integrable k (C.right w)
  · simp only [p, C.left_left, C.right_left, sq]
  · simp only [p, C.left_right, C.right_right, sq]

end Faces

/-- The analytic input for each cut is a sequence of conditional integral
factorizations. The graph and cut are geometric inputs. -/
def Board (F : (I → Bool) → ℝ) : Prop :=
  ∃ G : Faces I, ∀ e : G.E, ∃ C : G.Cut, C.side (G.s e) ≠ C.side (G.t e) ∧
    Nonempty (C.Kernel F)

theorem Board.step {F : (I → Bool) → ℝ} (h : Board F) :
    ∃ D, ReflectionStep F D := by
  obtain ⟨G, hg⟩ := h
  refine ⟨G.disagreements, fun v hv => ?_⟩
  obtain ⟨e, he⟩ := G.detects v hv
  obtain ⟨C, hcut, ⟨K⟩⟩ := hg e
  exact ⟨C.left v, C.right v, C.copies v, (K.factor v).schwarz, C.decrease v e hcut he⟩

end KS.Reflection

namespace KS.Chessboard
open KS.Reflection

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {r m : ℕ}

def allTiles (A : Fin r → Set Ω) : Set Ω := {ω | ∀ t, ω ∈ A t}

def fine (μ : Measure Ω) (A : Fin r → Set Ω) (v : Fin r → Bool) : ℝ :=
  μ.real {ω | ∀ i, v i = true → ω ∈ A i}

theorem subset_bound [IsProbabilityMeasure μ] (A : Fin r → Set Ω) (hr : 0 < r)
    (hc : Board (fine μ A)) {u : ℝ} (hu : 0 ≤ u) (ha : μ.real (allTiles A) ≤ u ^ r)
    (s : Finset (Fin r)) : μ.real {ω | ∀ i ∈ s, ω ∈ A i} ≤ u ^ s.card := by
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨D,h⟩ := hc.step
  have ht : fine μ A (fun _ => false) = 1 := by simp [fine, Measure.real]
  have hh : fine μ A (fun _ => true) ≤ u ^ Fintype.card (Fin r) := by
    simpa [fine, allTiles] using ha
  simpa [fine] using selected_tiles (fine μ A) D (fun _ => measureReal_nonneg) h s true false hu hh ht

def coarse (μ : Measure Ω) (normal exceptional : Fin m → Set Ω) (v : Fin m → Bool) : ℝ :=
  μ.real {ω | ∀ i, ω ∈ (if v i then exceptional i else normal i)}

/-- Geometric data for a mixed chessboard. An ordinary supercell contains
eight current tiles. An exceptional supercell carries an earlier tile, with
distinct images in the earlier tiling across all reflected copies. -/
structure Grouping (μ : Measure Ω) (A : Fin (8*m) → Set Ω) (B : Fin r → Set Ω) (t : Fin r) where
  exceptional : Fin m
  image : Fin m ↪ Fin r
  image_eq : image exceptional = t
  group : Fin m → Fin 8 → Fin (8*m)
  covers : ∀ i, ∃ c k, group c k = i
  factors : Board (coarse μ (fun c => {ω | ∀ k, ω ∈ A (group c k)}) (fun c => B (image c)))

theorem Grouping.mixed [IsProbabilityMeasure μ] {A : Fin (8*m) → Set Ω}
    {B : Fin r → Set Ω} {t : Fin r} (G : Grouping μ A B t)
    (hm : 0 < m) (hr : 0 < r) (hc : Board (fine μ B)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : μ.real (allTiles A) ≤ u ^ (8*m)) (hB : μ.real (allTiles B) ≤ v ^ r) :
    μ.real (allTiles A ∩ B t) ≤ u ^ (8*m-8)*v := by
  obtain ⟨D,h⟩ := G.factors.step
  apply mixed_exponents hm hu hv
  suffices μ.real (allTiles A ∩ B t) ^ Fintype.card (Fin m) ≤
      (u ^ (8 * Fintype.card (Fin m))) ^ (Fintype.card (Fin m) - 1) * v ^ Fintype.card (Fin m) by simpa using this
  refine mixed_power _ D (fun _ => measureReal_nonneg) h G.exceptional true false
    measureReal_nonneg ?_ ?_ ?_
  · refine measureReal_mono ?_
    intro ω hω c
    by_cases he : c = G.exceptional
    · simpa [he,G.image_eq] using hω.2
    · simp only [he, if_false, Bool.false_eq_true, Set.mem_setOf_eq]
      exact fun k => hω.1 _
  · have hs := subset_bound B hr hc hv hB (univ.map G.image)
    simp only [card_map, card_univ] at hs
    refine le_trans (measureReal_mono ?_) hs
    intro ω hω i hi
    obtain ⟨c,_,rfl⟩ := mem_map.mp hi
    simpa using hω c
  · rw [Fintype.card_fin]
    refine le_trans (measureReal_mono ?_) hA
    intro ω hω i
    obtain ⟨c,k,rfl⟩ := G.covers i
    have hh := hω c
    simp only [Bool.false_eq_true, if_false, Set.mem_setOf_eq] at hh
    exact hh k

/-- Each level has eight tilings, each made of eight tiles per supercell. -/
abbrev Tiling (Ω : Type) (m : ℕ → ℕ) := ∀ j : ℕ, Fin 8 → Fin (8*m j) → Set Ω

def old {m : ℕ → ℕ} (A : Tiling Ω m) (k : ℕ) : Set Ω :=
  ⋃ i ∈ range k, ⋃ a : Fin 8, ⋃ t : Fin (8*m i), A i a t

theorem old_inter [IsProbabilityMeasure μ] {m : ℕ → ℕ} (A : Tiling Ω m)
    (D : Set Ω) (k : ℕ) (c : ℝ) (u : ℕ → ℝ)
    (h : ∀ i < k, ∀ b t, μ.real (D ∩ A i b t) ≤ c * u i) :
    μ.real (D ∩ old A k) ≤ c * mass (fun i => 8*m i) u k := by
  simp only [old, Set.inter_iUnion, mass, mul_sum]
  refine le_trans (measureReal_biUnion_finset_le _ _) (sum_le_sum ?_)
  intro i hi
  calc
    _ ≤ ∑ _ : Fin 8, ∑ _ : Fin (8*m i), c * u i := by
      refine le_trans (measureReal_iUnion_fintype_le _) (sum_le_sum ?_)
      intro b _
      exact le_trans (measureReal_iUnion_fintype_le _) (sum_le_sum fun t _ => h i (mem_range.mp hi) b t)
    _ = _ := by simp; ring

/-- Witnesses for the regular contribution (R2). The earlier energy is W,
the current energy is E, and K is the deterministic loss over the bounded
number of intervening steps. The moment at the earlier level costs exp L.
The scalar inequality records the large-side-length threshold. -/
structure RegularMoment (μ : Measure Ω) (A : Set Ω) (R : ℕ) (z : ℝ) where
  G : Set Ω
  subset : A ⊆ G
  measurable : MeasurableSet A
  E : Ω → ℝ
  W : Ω → ℝ
  K : ℝ
  pos : 0 < K
  rate : ℝ
  nonneg : 0 ≤ rate
  threshold : ℝ
  L : ℝ
  energy : ∀ ω ∈ A, threshold * R ≤ E ω
  curvature : ∀ ω ∈ A, E ω ≤ K * W ω
  integrable : IntegrableOn (fun ω => exp (rate * W ω)) G μ
  moment : (∫ ω in G, exp (rate * W ω) ∂μ) ≤ exp L
  balance : L - rate * (threshold * R / K) ≤ (R : ℝ) * z

theorem RegularMoment.bound [IsFiniteMeasure μ] {A : Set Ω} {R : ℕ} {z : ℝ}
    (H : RegularMoment μ A R z) : μ.real A ≤ exp z ^ R := by
  let q := H.rate * (H.threshold * R / H.K)
  have h : μ.real A * exp q ≤ exp H.L := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine le_trans (setIntegral_mono_on (integrableOn_const.mpr (Or.inr (measure_lt_top _ _)))
      (H.integrable.mono_set H.subset) H.measurable ?_) ?_
    · intro ω hω
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ H.nonneg
      rw [div_le_iff₀ H.pos, mul_comm (H.W ω)]
      exact (H.energy ω hω).trans (H.curvature ω hω)
    · exact (setIntegral_mono_set H.integrable (Eventually.of_forall fun _ => (exp_pos _).le)
        (Eventually.of_forall fun _ hω => H.subset hω)).trans H.moment
  rw [← le_div_iff₀ (exp_pos q), ← exp_sub] at h
  rw [← exp_nat_mul]
  exact h.trans (exp_le_exp.mpr H.balance)


/-- The entropy cost in (R2) is uniformly absorbed for all tile counts.
Here a bounds the logarithmic cost per tile, L the total log moment, and
Q the exponent gained from the energy threshold. -/
theorem moment_balance (a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∃ N : ℝ, ∀ n : ℝ, N ≤ n → ∀ (R : ℕ) (L Q : ℝ),
      L ≤ a * log (2+n) * R → 8*d*scale n * R ≤ Q →
      L - Q ≤ (R : ℝ) * (-4 * (d * scale n)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/50 by norm_num)).bound
      (show 0 < 2*d/a by positivity))
  refine ⟨max 2 B, ?_⟩
  intro n hn R L Q hL hQ
  obtain ⟨h₂,hb⟩ := max_le_iff.mp hn
  have hn' : 0 < n := by linarith
  have hlog := hB n hb
  change ‖log n‖ ≤ 2*d/a * ‖scale n‖ at hlog
  have hs : 0 ≤ scale n := Real.rpow_nonneg hn'.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs] at hlog
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlog) ha.le
  rw [← mul_assoc, mul_div_cancel₀ _ ha.ne'] at h₁
  have h₂' := Real.log_le_log (show 0 < 2+n by linarith)
    (show 2+n ≤ n ^ 2 by nlinarith)
  rw [Real.log_pow] at h₂'
  push_cast at h₂'
  have he : a * log (2+n) ≤ 4 * d * scale n := by
    linarith [mul_le_mul_of_nonneg_left h₂' ha.le]
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) R)]

/-- Inputs to the exceptional split. The regular estimate only concerns the
fully disseminated event outside all sufficiently early bad tiles. -/
structure BoardHistory (μ : Measure Ω) (d C nFinal : ℝ) (failure : Set Ω) where
  J : ℕ
  n : ℕ → ℝ
  m : ℕ → ℕ
  tiles : Tiling Ω m
  final : n J = nFinal
  counts : ∀ j ≤ J, 0 < m j ∧ ((8*m j : ℕ) : ℝ) ≤ C * n j ^ 3
  ratio : ∀ i, i + 1 ≤ J → 2 * n (i+1) ≤ n i
  board : ∀ j ≤ J, ∀ a, Board (fine μ (tiles j a))
  group : ∀ j ≤ J, ∀ a i, i < j+1-200 → ∀ b t, Nonempty (Grouping μ (tiles j a) (tiles i b) t)
  regular : ∀ j ≤ J, ∀ a, RegularMoment μ (allTiles (tiles j a) \ old tiles (j+1-200))
    (8*m j) (-4 * (d * scale (n j)))
  cover : failure ⊆ old tiles (J+1)

/-- Taking the maximal full tiling separately at each scale gives the
recurrence even when events on distinct scales are dependent. -/
theorem BoardHistory.history [IsProbabilityMeasure μ] {d C nFinal : ℝ} {failure : Set Ω}
    (B : BoardHistory μ d C nFinal failure) : History d C nFinal (μ.real failure) := by
  classical
  let R := fun i => 8*B.m i
  let p := fun i a => μ.real (allTiles (B.tiles i a))
  choose a _ ha using fun i => exists_max_image univ (p i) univ_nonempty
  let u := fun i => p i (a i) ^ ((R i : ℝ)⁻¹)
  have hR (i) (hi : i ≤ B.J) : 0 < R i := Nat.mul_pos (by decide) (B.counts i hi).1
  have hu (i) : 0 ≤ u i := Real.rpow_nonneg measureReal_nonneg _
  have he (i) (hi : i ≤ B.J) : u i ^ R i = p i (a i) :=
    Real.rpow_inv_natCast_pow measureReal_nonneg (hR i hi).ne'
  have hall (i) (hi : i ≤ B.J) (b) : μ.real (allTiles (B.tiles i b)) ≤ u i ^ R i := by
    rw [he i hi]
    exact ha i b (mem_univ b)
  refine ⟨B.J,B.n,R,u,B.final,?_,B.ratio,?_,?_⟩
  · intro i hi
    refine ⟨?_, (B.counts i hi).2⟩
    have h := (B.counts i hi).1
    unfold R
    omega
  · intro j hj
    rw [he j hj]
    let D := allTiles (B.tiles j (a j))
    let E := old B.tiles (j+1-200)
    have hs : D ⊆ (D \ E) ∪ (D ∩ E) := by
      intro ω hω
      by_cases he : ω ∈ E
      · exact Or.inr ⟨hω,he⟩
      · exact Or.inl ⟨hω,he⟩
    refine le_trans (measureReal_mono hs) ((measureReal_union_le _ _).trans
      (add_le_add (B.regular j hj (a j)).bound ?_))
    refine old_inter B.tiles D (j+1-200) _ u ?_
    intro i hi b t
    have hij : i ≤ B.J := by omega
    obtain ⟨G⟩ := B.group j hj (a j) i hi b t
    exact G.mixed (B.counts j hj).1 (hR i hij) (B.board i hij b) (hu j) (hu i)
      (hall j hj (a j)) (hall i hij b)
  · refine le_trans (measureReal_mono B.cover) ?_
    have ht := old_inter (μ := μ) B.tiles Set.univ (B.J+1) 1 u
    simp only [Set.univ_inter, one_mul] at ht
    apply ht
    intro i hi b t
    have hij : i ≤ B.J := by omega
    simpa using subset_bound (B.tiles i b) (hR i hij) (B.board i hij b)
      (hu i) (hall i hij b) {t}

theorem board_history_bound (d C : ℝ) (hd : 0 < d) [IsProbabilityMeasure μ] :
    ∃ N : ℝ, ∀ n : ℝ, N ≤ n → ∀ failure : Set Ω, BoardHistory μ d C n failure →
      μ.real failure ≤ exp (-d * n ^ (1 / 50 : ℝ)) := by
  obtain ⟨N,h⟩ := history_bound d C hd
  exact ⟨N, fun n hn _ B => h n _ hn B.history⟩

end KS.Chessboard

namespace KS
open ProbabilityTheory

/-- Restrict to a regular event with positive probability. The complementary
failure history is supplied by the tiling construction. -/
def Regular.ofBoard {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Parameters} {z : ℝ} {G : Set Ω} (hg : MeasurableSet G) (hp : μ G ≠ 0)
    (B : Chessboard.BoardHistory μ P.c P.A (exp z) Gᶜ) : Regular μ P z where
  event := G
  measurable := hg
  law := cond μ G
  prob := cond_isProbabilityMeasure hp
  conditional s _ := by
    have h : (μ G).toReal ≠ 0 := (ENNReal.toReal_pos hp (measure_ne_top _ _)).ne'
    rw [Measure.real, Measure.real, Measure.real, cond_apply hg, Set.inter_comm s,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    field_simp
  failures := B.history

/-- For sufficiently fine terminal spacing, the history estimate also proves
that conditioning on the regular event is well-defined. -/
def Regular.ofFineBoard {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Parameters} {z t : ℝ} {G : Set Ω} (hg : MeasurableSet G)
    (ht : TailBound P t) (hz : t ≤ z) (B : Chessboard.BoardHistory μ P.c P.A (exp z) Gᶜ) :
    Regular μ P z :=
  Regular.ofBoard hg (by
    have h := (ht.2 z _ hz B.history).trans_lt
      (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos P.hc) (exp_pos _)))
    intro he
    rw [Measure.real, prob_compl_eq_one_sub hg, he] at h
    simp at h) B

end KS
