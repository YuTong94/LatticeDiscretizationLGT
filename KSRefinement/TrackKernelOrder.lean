import KSRefinement.TrackAllOrders
import KSRefinement.HeatAllOrders
import KSRefinement.SlabAllOrders

/-!
# Short-time kernel comparison at any finite order

The spatial period, positive coupling and spacing are arbitrary after the
constants and chart have been chosen. Time in the kernel is a times the
aspect u. The product G a u is the dimensionless variance.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real Cube Hamiltonian.Poly WKB
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {J : ℕ} {G a u d b r D δ L : ℝ}

private theorem order_comparison (hb : LinkBox d) (w : Collar.Width d b r δ)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hl : Collar.Bounded b L)
    (hg : 0 < G) (ha : 0 < a) (hu : 0 < u) (hz : G*(a*u) ≤ 1)
    (hr : 2*(G*(a*u)) ≤ r) (hw : 16*u^2 ≤ δ)
    (hs : D*u^2 + ((J:ℝ)+1)*D*(G*(a*u)) ≤ δ)
    (ht : ∀ U : Config N, (fields U).Bounds U J D d u (phaseSlope U) (coeffSlope U))
    (K : Hamiltonian.Heat N G a) (U V : Config N)
    (hv : ∀ x i, Micro.localCost U V x i < r) :
    0 < Fields.parametrix J d G a u fields U V ∧
    |log (K.kernel (a*u) U V / Fields.parametrix J d G a u fields U V)| ≤
      (2*(N:ℝ)^2) * (Slab.residualConstant J (WKB.loss D) * (G*(a*u))^(J+1)
        + 2 * (G*(a*u)) * Collar.price 1 L (((J:ℝ)+2)*D) δ * exp (-δ/(G*(a*u)))) := by
  have hk := Fields.test_at_order (P := fields (N := N)) hb w hg ha hD hL hl hu hz hs
    (fun U => ⟨_,_,ht U⟩)
  obtain ⟨H⟩ := hk U V hv
  let B := (family N hg a).some
  have h := mul_pos ha hu
  have hw' : 16*(a*u)^2 ≤ δ*a^2 := by
    rw [mul_pow,mul_left_comm,mul_comm δ]
    exact mul_le_mul_of_nonneg_left hw (sq_nonneg a)
  have hA := Collar.price_nonneg hg hL
    (show 0 ≤ ((J:ℝ)+2)*D by positivity) w.loss
  obtain ⟨hp,hl'⟩ := B.log_comparison ha h hA w.loss hw' hr H
  refine ⟨hp,?_⟩
  rw [K.unique B.heat hg h]
  change |log (B.k (a*u) U V / _)| ≤ _
  rw [B.symmetric h]
  rw [Fields.scaledError_rate _ _ hg h,Micro.edges_card] at hl'
  push_cast at hl'
  exact hl'.trans_eq (by rw [pow_succ]; unfold Collar.price; ring)

/-- The short-time estimate (K1), including the single-link exponential term.
The box is fixed even before choosing the order. No spectral data, initial
tensor assignment, heat kernel remainder estimates or period bounds are assumed.
The inequality is required of every solution of the physical kernel equations. -/
theorem short_kernel_all_orders :
    ∃ d : ℝ, LinkBox d ∧ ∀ J : ℕ, ∃ c r ε C γ : ℝ,
      0 < c ∧ 0 < r ∧ 0 < ε ∧ 0 < C ∧ 0 < γ ∧
      ∀ (N : ℕ) [NeZero N] (G a u : ℝ), 0 < G → 0 < a → 0 < u →
        u ≤ c → G*(a*u) ≤ ε →
      ∀ (K : Hamiltonian.Heat N G a) (U V : Config N), (∀ x i, Micro.localCost U V x i < r) →
        0 < Fields.parametrix J d G a u fields U V ∧
        |log (K.kernel (a*u) U V / Fields.parametrix J d G a u fields U V)| ≤
          C * (2*(N:ℝ)^2) * ((G*(a*u))^(J+1) + exp (-γ/(G*(a*u)))) := by
  obtain ⟨d,hb,H⟩ := uniform_all_orders
  obtain ⟨b,r,δ,w⟩ := Collar.choose hb.pos
  obtain ⟨L,hL,hl⟩ := Collar.bound b
  refine ⟨d,hb,fun J => ?_⟩
  obtain ⟨D,hD,ht⟩ := H J
  let A := Collar.price 1 L (((J:ℝ)+2)*D) δ
  let B := Slab.residualConstant J (WKB.loss D)
  have hδ := w.loss
  have hA : 0 ≤ A := Collar.price_nonneg (by norm_num) hL (by positivity) hδ
  have hB : 0 ≤ B := by
    have := WKB.loss_nonneg hD
    unfold B Slab.residualConstant
    positivity
  have hρ := radius_pos
  let c := min radius (min 1 (δ / (2*(16+D))))
  let ε := min 1 (min (r/2) (δ/(2*(1+((J:ℝ)+1)*D))))
  let C := 1+B+2*A
  have hR := w.radius
  refine ⟨c,r,ε,C,δ,by unfold c; positivity,hR,by unfold ε; positivity,
    by unfold C; positivity,hδ,?_⟩
  intro N _ G a u hg ha hu hc he K U V hv
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hu' : u^2 ≤ u := by nlinarith only [hu,h₃]
  have hx := (le_div_iff₀ (by positivity : 0 < 2*(16+D))).mp h₄
  have hw : 16*u^2 ≤ δ := by linarith only [hu',hx,hu,mul_nonneg hu.le hD]
  obtain ⟨hz,hz'⟩ := le_min_iff.mp he
  obtain ⟨hr,hy⟩ := le_min_iff.mp hz'
  have hy' := (le_div_iff₀ (by positivity : 0 < 2*(1+((J:ℝ)+1)*D))).mp hy
  have hs : D*u^2 + ((J:ℝ)+1)*D*(G*(a*u)) ≤ δ := by
    linarith only [mul_le_mul_of_nonneg_left hu' hD,hx,hu,hy',show 0 < G*(a*u) by positivity]
  obtain ⟨hp,hk⟩ := order_comparison hb w hD hL hl hg ha hu hz (by linarith only [hr]) hw hs
    (fun U => ht N U u h₁) K U V hv
  have hm : 2 * (G*(a*u)) * A ≤ C := by
    unfold C
    linarith only [hB,mul_le_mul_of_nonneg_right hz hA]
  have hn : B ≤ C := by unfold C; linarith only [hA]
  refine ⟨hp,hk.trans ?_⟩
  rw [mul_comm C,mul_assoc _ C,mul_add C]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hn (by positivity)) (mul_le_mul_of_nonneg_right hm
      (exp_pos _).le)) (by positivity)

end KS.Microscopic.Path
