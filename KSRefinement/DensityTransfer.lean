import KSRefinement.BoxDensity

/-!
# Scalar and first derivative errors at matched fine roots

The two truncations use identical tensors. Differentiating that exact
identity on a matched coordinate line leaves only derivatives of the
two tails. Their decay in the root-to-coordinate distance is retained.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay Real Trial Block Smooth
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R μ t D C : ℝ} {B V : Links}
  {x : Source N T k → ℝ} {w : Source M P k → ℝ} {v : Jets}

def DensityBound (μ C : ℝ) :=
  ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B, ∀ {D : ℝ} {v : Jets},
    0 ≤ D → (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 → ∀ i, ∀ x : Source N T k → ℝ,
    let f := clippedRoot N T k μ t v B i
    DifferentiableAt ℝ f x ∧ |f x| ≤ D*C ∧
      ∀ j, |gradVec f x j| ≤ D*C*exp (-(μ/2)*dist (finePos N T k j) (rootPos N T k i))

theorem density_bound (hμ : 0 < μ) : ∃ C, 0 ≤ C ∧ DensityBound μ C := by
  obtain ⟨a,ha,h₁⟩ := controlled 0
  obtain ⟨b,hb,h₂⟩ := root_derivatives hμ 0 (zero_le_one.trans ha)
  obtain ⟨c,hc,h₃⟩ := root_decay hμ 1
  refine ⟨b+c,by positivity,?_⟩
  intro N T k _ _ B D v hD hv t ht i x
  obtain ⟨hs,hd⟩ := h₃ N T k B hv ht i
  refine ⟨hs.differentiable (by simp) x,?_,fun j => ?_⟩
  · have he := (h₂ (h₁ N T k B) hv ht (site i)).estimate 0 le_rfl x
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) hD)
  have he := hd x (fun _ => unit j) 0 j rfl
  simp only [iteratedFDeriv_one_apply,Real.norm_eq_abs,Flat.unit_norm,Finset.prod_const_one,
    mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) hD) (exp_pos _).le)

theorem coordinate_rate {I : Type} [Fintype I] [DecidableEq I]
    {f : (I → ℝ) → ℝ} {x : I → ℝ} (hf : DifferentiableAt ℝ f x) (i : I) :
    HasDerivAt (fun r : ℝ => f (x+r • unit i)) (gradVec f x i) 0 := by
  have he : HasDerivAt (fun r : ℝ => x+r • unit i) (unit i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (unit i)).const_add x
  have hh := hf.hasFDerivAt
  rw [show x = x + (0:ℝ) • unit i by simp] at hh
  simpa only [Function.comp_def,zero_smul,add_zero,gradVec] using hh.comp_hasDerivAt 0 he

private theorem exchange {a b c d : ℝ} (h : a-b = c-d) : a-c = b-d := by linarith

theorem Agrees.value (h : Agrees z y R B V) (hz : Fits N T R)
    (hb : Repeats N T B) (hv : Repeats M P V) (i : SmallPoint N T k)
    (hi : dist (Flat.position z) (rootPos N T k i) ≤ R)
    (hμ : 0 < μ) (hD : 0 ≤ D) (hd : ∀ d, ‖v d‖ ≤ D) (ht : |t| ≤ 1)
    (hc : DensityBound (μ/2) C) (he : Matches z y R x w) :
    |clippedRoot N T k μ t v B i x - clippedRoot M P k μ t v V (copyFine k z y i) w| ≤
      2*D*exp (μ/2)*C*exp (-(μ/2)*(R-dist (Flat.position z) (rootPos N T k i))) := by
  obtain ⟨u,hu,hf⟩ := h.truncate hz hb hv i hi hμ hd
  rw [exchange (hf t x w he)]
  exact (abs_sub _ _).trans ((add_le_add (hc N T k B (by positivity) hu ht i x).2.1
    (hc M P k V (by positivity) hu ht _ w).2.1).trans_eq (by ring))

theorem Agrees.partial (h : Agrees z y R B V) (hz : Fits N T R) (hy : Fits M P R)
    (hb : Repeats N T B) (hv : Repeats M P V) (i : SmallPoint N T k)
    (hi : dist (Flat.position z) (rootPos N T k i) ≤ R)
    (hμ : 0 < μ) (hD : 0 ≤ D) (hd : ∀ d, ‖v d‖ ≤ D) (ht : |t| ≤ 1)
    {A : ℝ} (ha : DensityBound μ A) (hc : DensityBound (μ/2) C)
    (he : Matches z y R x w) (j : Source N T k)
    (hj : dist (Flat.position z) (finePos N T k j) ≤ R) :
    |gradVec (clippedRoot N T k μ t v B i) x j -
      gradVec (clippedRoot M P k μ t v V (copyFine k z y i)) w (copyAxis k z y j)| ≤
      D*(exp (μ/2)*exp (-(μ/2)*(R-dist (Flat.position z) (rootPos N T k i))))*C *
        (exp (-(μ/2/2)*dist (finePos N T k j) (rootPos N T k i)) +
        exp (-(μ/2/2)*dist (finePos M P k (copyAxis k z y j)) (rootPos M P k (copyFine k z y i)))) := by
  obtain ⟨u,hu,hf⟩ := h.truncate hz hb hv i hi hμ hd
  let i' := copyFine k z y i
  let j' := copyAxis k z y j
  have hx := hc N T k B (by positivity) hu ht i x
  have hw := hc M P k V (by positivity) hu ht i' w
  have h₁ := (coordinate_rate (ha N T k B hD hd ht i x).1 j).sub (coordinate_rate hx.1 j)
  have h₂ := (coordinate_rate (ha M P k V hD hd ht i' w).1 j').sub (coordinate_rate hw.1 j')
  have heq := h₁.unique (h₂.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r => hf t _ _ (he.line hy j hj r)))
  rw [exchange heq,mul_add]
  exact (abs_sub _ _).trans (add_le_add (hx.2.2 j) (hw.2.2 j'))

end KS.Tile.Box
