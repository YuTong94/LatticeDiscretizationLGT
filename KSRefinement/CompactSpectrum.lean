import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact

/-!
# Compact self-adjoint operators on complex Hilbert spaces

We need this result for the inverse of a shifted Hamiltonian. A point of
maximum norm in the closure of the image of the unit ball gives an
eigenvector of the square. The argument also works on every closed
invariant subspace, so a maximal orthonormal family of eigenvectors is total.
-/

noncomputable section
namespace KS.CompactSpectrum
open Set Metric Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : E →L[ℂ] E}

/-- A compact symmetric operator on a nontrivial space has an eigenvector. -/
theorem eigenvector [Nontrivial E] (hc : IsCompactOperator T)
    (hs : T.toLinearMap.IsSymmetric) :
    ∃ x : E, x ≠ 0 ∧ ∃ r : ℝ, T x = (r : ℂ) • x := by
  let K := closure (T '' closedBall (0 : E) 1)
  have hK : IsCompact K := IsCompactOperator.isCompact_closure_image_closedBall
    (f := T.toLinearMap) hc 1
  have hm (x : E) (hx : ‖x‖ ≤ 1) : T x ∈ K :=
    subset_closure (mem_image_of_mem _ (by simpa [mem_closedBall] using hx))
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn ⟨_,hm 0 (by simp)⟩ continuous_norm.continuousOn
  have bd (x : E) : ‖T x‖ ≤ ‖y‖ * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have h : ‖T ((‖x‖⁻¹ : ℂ) • x)‖ ≤ ‖y‖ :=
      hmax (hm _ (by rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]))
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, inv_mul_le_iff₀ (norm_pos_iff.mpr hx), mul_comm] at h
    exact h
  by_cases h0 : y = 0
  · obtain ⟨x,hx⟩ := exists_ne (0 : E)
    refine ⟨x,hx,0,?_⟩
    simpa [h0] using bd x
  -- The maximizer is only known to be in the closure. Test it against y.
  have hclosed : IsClosed {u : E | ‖⟪y,u⟫_ℂ‖ ≤ ‖T y‖} :=
    isClosed_le (continuous_const.inner continuous_id).norm continuous_const
  have hinner : ‖⟪y,y⟫_ℂ‖ ≤ ‖T y‖ := by
    apply closure_minimal _ hclosed hy
    rintro _ ⟨x,hx,rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx
    change ‖⟪y,T x⟫_ℂ‖ ≤ _
    rw [← hs.apply_clm]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx')
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm] at hinner
  have hit : ‖T y‖ = ‖y‖ ^ 2 := le_antisymm (by simpa [sq] using bd y) hinner
  have hsquare : T (T y) = (‖y‖ : ℂ) ^ 2 • y := by
    have hnorm : ‖T (T y)‖ ^ 2 ≤ (‖y‖ * ‖T y‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (bd _) _
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hs.apply_clm,
      inner_self_eq_norm_sq_to_K, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_norm]
    change ‖T (T y)‖^2 - 2 * ((‖y‖ : ℂ)^2 * (‖T y‖ : ℂ)^2).re +
      (‖y‖^2 * ‖y‖)^2 ≤ 0
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hit] at hnorm ⊢
    linarith
  by_cases hz : T y + (‖y‖ : ℂ) • y = 0
  · exact ⟨y,h0,-‖y‖,by rw [Complex.ofReal_neg, neg_smul]; exact eq_neg_of_add_eq_zero_left hz⟩
  refine ⟨_,hz,‖y‖,?_⟩
  rw [map_add, map_smul, hsquare, smul_add, smul_smul, sq, add_comm]

/-- Restrict the operator to a closed invariant subspace. -/
def restrict (T : E →L[ℂ] E) {P : Submodule ℂ E} (h : ∀ x ∈ P, T x ∈ P) :
    P →L[ℂ] P :=
  (T.toLinearMap.restrict h).mkContinuous ‖T‖ (fun x => T.le_opNorm x.val)

theorem compact_restrict (hc : IsCompactOperator T)
    {P : Submodule ℂ E} (hp : IsClosed (P : Set E)) (h : ∀ x ∈ P, T x ∈ P) :
    IsCompactOperator (restrict T h) :=
  IsCompactOperator.restrict (f := T.toLinearMap) hc h hp

private def Family (T : E →L[ℂ] E) (w : Set E) : Prop :=
  Orthonormal ℂ (Subtype.val : w → E) ∧ ∀ x ∈ w, ∃ r : ℝ, T x = (r : ℂ) • x

private theorem maximal (T : E →L[ℂ] E) :
    ∃ w : Set E, Family T w ∧ ∀ u ⊇ w, Family T u → u = w := by
  have h0 : Family T ∅ := ⟨orthonormal_empty _ _, by simp⟩
  obtain ⟨w,hw⟩ := zorn_subset_nonempty {v | Family T v} (by
    intro c hc hchain _
    refine ⟨⋃₀ c, ⟨orthonormal_sUnion_of_directed hchain.directedOn
      (fun a ha => (hc ha).1), ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    rintro x ⟨a,ha,hx⟩
    exact (hc ha).2 x hx) _ h0
  exact ⟨w,hw.2.1,fun _ h hu => hw.2.eq_of_ge hu h⟩

private theorem family_total (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric)
    {w : Set E} (h : Family T w) (hmax : ∀ u ⊇ w, Family T u → u = w) :
    (Submodule.span ℂ w)ᗮ = ⊥ := by
  classical
  let P := (Submodule.span ℂ w)ᗮ
  by_contra hn
  have hi : ∀ x ∈ P, T x ∈ P := by
    intro x hx
    intro y hy
    rw [← hs.apply_clm]
    apply hx
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r,hr⟩ := h.2 z hz
      rw [hr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hz)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ _ hb
  letI : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨v,hv,r,hr⟩ := eigenvector
    (compact_restrict hc (Submodule.isClosed_orthogonal _) hi) (hs.restrict_invariant hi)
  let e := (‖v.val‖⁻¹ : ℂ) • v.val
  have hv0 : v.val ≠ 0 := fun hz => hv (Subtype.ext hz)
  have he : ‖e‖ = 1 := by
    rw [show e = _ from rfl, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have heP : e ∈ P := P.smul_mem _ v.property
  have hew : e ∉ w := by
    intro hw
    have hzero := heP e (Submodule.subset_span hw)
    simp [inner_self_eq_norm_sq_to_K, he] at hzero
  apply hew
  suffices insert e w = w from this ▸ mem_insert e w
  apply hmax _ (subset_insert _ _)
  constructor
  · rw [orthonormal_subtype_iff_ite]
    intro x hx y hy
    rcases eq_or_mem_of_mem_insert hx with rfl | hx <;>
      rcases eq_or_mem_of_mem_insert hy with rfl | hy
    · simp [inner_self_eq_norm_sq_to_K, he]
    · rw [if_neg (show e ≠ y from fun h => hew (h ▸ hy))]
      exact inner_eq_zero_symm.mpr (heP y (Submodule.subset_span hy))
    · rw [if_neg (show x ≠ e from fun h => hew (h ▸ hx))]
      exact heP x (Submodule.subset_span hx)
    · exact (orthonormal_subtype_iff_ite.mp h.1) x hx y hy
  · intro x hx
    rcases eq_or_mem_of_mem_insert hx with rfl | hx
    · have heig : T v.val = (r : ℂ) • v.val := congrArg Subtype.val hr
      exact ⟨r,by unfold e; rw [map_smul, heig, smul_comm]⟩
    exact h.2 x hx

/-- A separable infinite-dimensional Hilbert space admits an energy basis
indexed by the natural numbers. The eigenvalues are real. -/
theorem basis [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric)
    (hinf : ¬FiniteDimensional ℂ E) :
    ∃ (b : HilbertBasis ℕ ℂ E) (r : ℕ → ℝ), ∀ i, T (b i) = (r i : ℂ) • b i := by
  obtain ⟨w,hw,hmax⟩ := maximal T
  have ht := family_total hc hs hw hmax
  letI : Infinite w := by
    refine ⟨fun hfin => ?_⟩
    letI : Finite w := hfin
    letI : Fintype w := Fintype.ofFinite _
    have hd : (Submodule.span ℂ (range (Subtype.val : w → E)))ᗮ = ⊥ := by simpa using ht
    exact hinf (FiniteDimensional.of_fintype_basis
      (HilbertBasis.mkOfOrthogonalEqBot hw.1 hd).toOrthonormalBasis.toBasis)
  have hd : Pairwise (Function.onFun Disjoint (fun i : w => ball i.val (1/2))) := by
    intro i j hij
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have h₁ := norm_sub_sq (𝕜 := ℂ) i.val j.val
    have h₂ : ⟪i.val,j.val⟫_ℂ = 0 := hw.1.inner_eq_zero hij
    have hi : ‖i.val‖ = 1 := hw.1.norm_eq_one i
    have hj : ‖j.val‖ = 1 := hw.1.norm_eq_one j
    rw [h₂,hi,hj] at h₁
    norm_num at h₁
    nlinarith [norm_nonneg (i.val-j.val)]
  have hc' : w.Countable := hd.countable_of_isOpen_disjoint (fun _ => isOpen_ball)
    (fun i => ⟨_, mem_ball_self (by norm_num : (0 : ℝ) < 1/2)⟩)
  letI : Encodable w := hc'.toEncodable
  letI := Denumerable.ofEncodableOfInfinite w
  let u := (Denumerable.eqv w).symm
  let f : ℕ → E := fun i => (u i).val
  have hon : Orthonormal ℂ f := hw.1.comp u u.injective
  have hr : range f = w := by
    change range (Subtype.val ∘ u) = w
    rw [range_comp, u.surjective.range_eq]
    simp
  have hbot : (Submodule.span ℂ (range f))ᗮ = ⊥ := hr.symm ▸ ht
  choose r h using (fun i => hw.2 (f i) (u i).property)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hon hbot, r, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact h

end KS.CompactSpectrum
