import KSRefinement.RatioSlope

/-!
# The classical assignment at different incoming ratios

The two centered site energies and both contributions to the change
of the compensating first variation have the same comparison exponent.
Summation over children is bounded by the full number of fine sites.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

variable {B : Interaction S} (G : ShellChart B k)

theorem correction_comparison (h : A.ComparedAt p) (hB : B.Regular) (h' : B.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n z x, ‖x‖ < s →
      ‖G.siteSlope (j+S.k*n) (cubeInput i x) (Q.centerGap G (j+S.k*n) (cubeInput i x)) z -
        G.siteSlope (l+S.k*n) (cubeInput i x) (Q.centerGap G (l+S.k*n) (cubeInput i x)) z‖ ≤
        u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.center_comparison h
  obtain ⟨b,hb,v,hv,h₂⟩ := G.center_comparison h'
  obtain ⟨c,hc,w,y,hw,hy,h₃⟩ := G.slope_comparison hB h'
  obtain ⟨d,hd,h₄⟩ := Q.gap_small G
  have h₀ : 0 < d/12 := by positivity
  refine ⟨_,lt_min (lt_min ha hb) (lt_min hc h₀),_,hw.add (hy.mul (hu.add hv)),?_⟩
  intro i j l n z x hx
  obtain ⟨hL,hR⟩ := lt_min_iff.mp hx
  obtain ⟨ha',hb'⟩ := lt_min_iff.mp hL
  obtain ⟨hc',hd'⟩ := lt_min_iff.mp hR
  have hz := h₄ _ _ (j+S.k*n) (cubeInput i x) ((angles_small hd'.le).regular 0)
  refine (h₃ i j l n z x hc' _ _ (hz.le.trans (min_le_left ..))).trans ?_
  rw [add_mul (w i),mul_assoc (y i)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (hy.nonneg i))
  rw [centerGap,centerGap,sub_sub_sub_comm,add_mul (u i)]
  exact (norm_sub_le ..).trans (add_le_add (h₁ i j l n x ha') (h₂ i j l n x hb'))

theorem collectAt_compare {I Z : Type} [Fintype I] [DecidableEq Z] (f : I → Z)
    {g g' : I → ℝ} {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖g i - g' i‖ ≤ C) (z : Z) :
    ‖collectAt f g z - collectAt f g' z‖ ≤ Fintype.card I * C := by
  rw [collectAt,collectAt,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => C) ?_).trans_eq ?_)
  · intro i _
    split
    · exact h i
    simpa using hc
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem compensated_rate (hA : A.Regular) (h : A.ComparedAt p)
    (hB : B.Regular) (hb : G.R.Adequate) (h' : B.ComparedAt p) :
    (Q.compensated G hB hb).ValueRate p 0 := by
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.centered_site_comparison hA h
  obtain ⟨b,hb',v,hv,h₂⟩ := Q.correction_comparison G h hB h'
  have hc := (Subexponential.const (norm_nonneg ((2:ℝ)^k))).mul
    ((sites_majorant k).mul (hu.add hv))
  refine ⟨_,lt_min ha hb',_,hc,?_⟩
  intro j l n i x hx
  obtain ⟨ha',hb''⟩ := lt_min_iff.mp hx
  let U := cubeInput i x
  change ‖(Q.compensated G hB hb).outputRoot (j+S.k*n) U 0 0 -
    (Q.compensated G hB hb).outputRoot (l+S.k*n) U 0 0‖ ≤ _
  rw [Q.compensated_zero G hB hb,Q.compensated_zero G hB hb,← mul_sub,
    norm_mul,mul_assoc ‖(2:ℝ)^k‖,mul_assoc (sites _ _ _)]
  refine mul_le_mul_of_nonneg_left
    (collectAt_compare _ (mul_nonneg (add_nonneg (hu.nonneg _) (hv.nonneg _))
      (by positivity)) ?_ _) (norm_nonneg _)
  intro z
  rw [sub_sub_sub_comm,add_mul (u i)]
  exact (norm_sub_le ..).trans (add_le_add (h₁ i j l n z x ha') (h₂ i j l n z x hb''))

theorem classical_rate (hA : A.Regular) (h : A.ComparedAt p) (hp : S.Allows p) :
    Q.stationaryAssignment.ValueRate p 0 :=
  Q.compensated_rate (reference S k) hA h S.quadratic_regular (reference_adequate S k)
    hp.quadratic_compared

theorem classical_array_rate (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hp : S.Allows p)
    {a : Decay.KernelCost} (ht : Q.stationaryAssignment.TaylorDecay a)
    (d : Iteration.Degree 5) (hd : d.ell = 0) (hq : 0 < q) (hl : q < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ : ℝ, ∀ hm : μ < a.rate, μ < η →
      MeshRate S q (fun m => ht.extract hm m d) :=
  Q.stationary_rate hA ha ht (d := d) (hd.symm ▸ Q.classical_rate hA h hp) hq hl

end KS.Tile.ShellChart
