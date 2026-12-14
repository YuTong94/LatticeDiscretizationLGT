import KSRefinement.GramRows
import KSRefinement.FlatGap
import KSRefinement.Windows
import KSRefinement.InverseDecay

/-!
# The constraint Gram matrix away from the flat configuration

A reference linear constraint may be selected independently on each box.
Its right inverse is required to have a fixed squared operator norm bound.
For the actual constraint only forward estimates enter. A single box
radius, error tolerance, inverse decay rate and prefactor work at every
refinement level and on every periodic rectangular torus.
-/

noncomputable section
namespace KS.Decay
open Real Finset
open scoped Matrix

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ A B D M δ : ℝ}

omit [Fintype X] in
theorem gram_symmetric (L : Matrix X Y ℝ) (i j : X) :
    (L * Lᵀ) i j = (L * Lᵀ) j i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

/-- The flat matrix and its right inverse may change with the center a. -/
structure GramChart [DecidableEq X] [PseudoMetricSpace X]
    (L : Matrix X Y ℝ) (μ A B D M δ : ℝ) where
  d : X → Y → ℝ
  nonneg : ∀ i k, 0 ≤ d i k
  triangle : ∀ i j k, dist i j ≤ d i k + d j k
  rows : RectRows d μ A L
  cols : RectRows (flip d) μ B Lᵀ
  flat : X → Matrix X Y ℝ
  R : X → Matrix Y X ℝ
  right : ∀ a, flat a * R a = 1
  bound : ∀ a v, mass (R a *ᵥ v) ≤ D * mass v
  flatRows : ∀ a i, ∑ k, |flat a i k| ≤ A
  rowDiff : ∀ a i, dist i a < M → ∑ k, |L i k - flat a i k| ≤ δ
  colDiff : ∀ a k, ∑ j, (if dist j a < M then |L j k - flat a j k| else 0) ≤ δ

/-- The gap from the flat right inverse and the two row bounds determine
a sufficient radius and tolerance before the side counts are chosen. -/
theorem gram_parameters (hμ : 0 < μ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 < D) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ * B + A * δ ≤ (1/D) / 4 ∧
      8*64*(A*B) / (M^2*μ^2) ≤ (1/D) / 4 := by
  let g : ℝ := (1/D) / 4
  have hg : 0 < g := by unfold g; positivity
  let r := 8*64*(A*B) / (g*μ^2)
  have hr : 0 ≤ r := by unfold r; positivity
  let M := Real.sqrt r + 1
  have hM : 0 < M := by unfold M; positivity
  let δ := g / (A+B+1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨M, δ, hM, hδ, ?_, ?_⟩
  · have heq : δ * (A+B+1) = g :=
      div_mul_cancel₀ _ (by positivity : A+B+1 ≠ 0)
    change δ * B + A * δ ≤ g
    linarith
  · have hle : r ≤ M ^ 2 := by
      unfold M
      nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg r]
    have h := (div_le_iff₀ (by positivity : 0 < g*μ^2)).mp hle
    rw [div_le_iff₀ (by positivity : 0 < M^2*μ^2)]
    exact h.trans_eq (by change M^2 * (g*μ^2) = g * (M^2*μ^2); ring)

theorem GramChart.gap [DecidableEq X] [PseudoMetricSpace X]
    {L : Matrix X Y ℝ} (p : GramChart L μ A B D M δ)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 < D)
    (hM : 0 < M) (hδ : 0 ≤ δ) (he : δ * B + A * δ ≤ (1/D) / 4)
    (hs : 8*64*(A*B) / (M^2*μ^2) ≤ (1/D) / 4)
    (hdbl : ∀ i j : X, ((univ.filter fun a => dist i a < M).card : ℝ) ≤
      64 * ((univ.filter fun a => dist j a < M/2).card : ℝ)) :
    Gap ((1/D)/2) (L * Lᵀ) := by
  refine ball_half_gap hμ (by norm_num : (0:ℝ) ≤ 64) hM
    (gram_symmetric L) (gram_rows hμ.le hB p.triangle p.rows p.cols) hdbl
    (fun a => p.flat a * (p.flat a)ᵀ)
    (fun a => gram_gap _ _ (p.right a) hD (p.bound a))
    (fun a => gram_symmetric (p.flat a)) ?_ he hs
  intro a
  have hc : ∀ k, ∑ j, |L j k| ≤ B :=
    p.cols.unweighted hμ.le (fun k j => p.nonneg j k)
  have hh := gram_near (F := p.flat a) (L := L) (tentWindow M a)
    hA hB hδ (p.flatRows a) hc
    (fun i hi => p.rowDiff a i ((tentWindow_support hM a i).mp hi))
    (by simpa only [tentWindow_support hM] using p.colDiff a)
  simpa only [tentWindow_support hM] using hh

/-- Uniform weighted resolvents of L Lᵀ, including its inverse at u=0.
The fine index set can vary arbitrarily, including after tree fixing. -/
theorem gram_all_tori (T : Type) [Fintype T] [DecidableEq T]
    (hμ : 0 < μ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 < D) :
    ∃ M δ η V : ℝ, 0 < M ∧ 0 < δ ∧ 0 < η ∧ η ≤ μ/2 ∧ 0 < V ∧
      ∀ (n m k : ℕ) [NeZero n] [NeZero m] [NeZero k] (Y : Type) [Fintype Y]
        (L : Matrix (TorusIndex n m k T) Y ℝ), GramChart L μ A B D M δ →
        Gap ((1/D)/2) (L * Lᵀ) ∧ Rows μ (A*B) (L * Lᵀ) ∧
        Controlled η V ((1/D)/2) (L * Lᵀ) := by
  obtain ⟨M, δ, hM, hδ, he, hs⟩ := gram_parameters hμ hA hB hD
  obtain ⟨η, V, hη, hη', hV, hh⟩ := all_tori T
    (by positivity : (0:ℝ) < (1/D)/2) hμ (A*B)
  refine ⟨M, δ, η, V, hM, hδ, hη, hη', hV, ?_⟩
  intro n m k _ _ _ Y _ L p
  have hg := p.gap hμ hA hB hD hM hδ.le he hs (torus_doubling M)
  have hr := gram_rows hμ.le hB p.triangle p.rows p.cols
  exact ⟨hg, hr, hh n m k _ (gram_symmetric L) hg hr⟩

omit [Fintype X] in
theorem RectRows.weaken_rate {d : X → Y → ℝ} {η : ℝ} {L : Matrix X Y ℝ}
    (h : RectRows d μ A L) (hd : ∀ i k, 0 ≤ d i k) (hη : η ≤ μ) :
    RectRows d η A L := by
  intro i
  refine le_trans ?_ (h i)
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη (hd i k))) (abs_nonneg _)

/-- Locality of the canonical right inverse and orthogonal projection
in the implicit change of variables. Both retain the rate of the Gram
inverse, without further loss. Distances use a common length unit. -/
theorem GramChart.projection [DecidableEq X] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {L : Matrix X Y ℝ} {η V : ℝ} (p : GramChart L μ A B D M δ)
    (hA : 0 ≤ A) (hD : 0 < D)
    (hη : 0 < η) (hη' : η ≤ μ/2) (hV : 0 < V)
    (h : Controlled η V ((1/D)/2) (L * Lᵀ))
    (cross : ∀ i j k, p.d j k ≤ p.d i k + dist i j)
    (fine : ∀ i k l, dist k l ≤ p.d i k + p.d i l) :
    let C := V / (((1/D)/2)/2)
    let R := Lᵀ * (L * Lᵀ)⁻¹
    L * R = 1 ∧ RectRows (flip p.d) η (B*C) R ∧
      Rows η (B*C*A) (flatProjection L) := by
  intro C R
  have hημ : η ≤ μ := by linarith
  have hR : RectRows (flip p.d) η (B*C) R :=
    (p.cols.weaken_rate (fun k i => p.nonneg i k) hημ).mul
      (e := dist) h.at_zero.2.2 hη.le (by unfold C; positivity)
      (fun k j i => cross i j k)
  refine ⟨?_, hR, ?_⟩
  · unfold R
    rw [← Matrix.mul_assoc, h.at_zero.1]
  · rw [flatProjection, ← Matrix.mul_assoc]
    exact hR.mul (r := dist) (p.rows.weaken_rate p.nonneg hημ)
      hη.le hA (fun k l i => fine i k l)

end KS.Decay
