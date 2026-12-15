import KSRefinement.WilsonGaugeRate
import KSRefinement.SpatialBootstrapNorm

/-!
# A common large parameter for the rough-data argument

The constants in the local law are fixed before choosing either
lattice. The two smallness tests are polynomial in that parameter.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Real
variable {K t u τ A : ℝ} {f g : Data N} {a : Vertex N}

structure Scale (K : ℝ) : Prop where
  large : 10000 ≤ K
  smooth : Tame K
  stencil_mass : mass ≤ K
  chart : Radius K⁻¹

theorem Scale.one (h : Scale K) : 1 ≤ K := by linarith only [h.large]
theorem Scale.pos (h : Scale K) : 0 < K := zero_lt_one.trans_le h.one

theorem scale_threshold : ∃ B : ℝ, 1 ≤ B ∧ ∀ K, B ≤ K → Scale K := by
  obtain ⟨C,hC,hc⟩ := tame_exists
  obtain ⟨ρ,hr⟩ := radius_exists
  let B := max (max (10000:ℝ) C) (max mass ρ⁻¹)
  have hb : 10000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  refine ⟨B,by linarith,fun K hK => ?_⟩
  have hi : K⁻¹ ≤ ρ := by
    have hh : ρ⁻¹ ≤ K := (le_max_right ..).trans ((le_max_right ..).trans hK)
    exact (inv_anti₀ (inv_pos.mpr hr.pos) hh).trans_eq (inv_inv _)
  exact ⟨hb.trans hK,fun o p hp => (hc o p hp).mono
    ((le_max_right ..).trans ((le_max_left ..).trans hK)),
    (le_max_left ..).trans ((le_max_right ..).trans hK),
    ⟨inv_pos.mpr (by linarith),hi.trans hr.unit,
      (mul_le_mul_of_nonneg_left hi (by norm_num)).trans_lt hr.margin,
      fun v hv => hr.inverse v (hv.trans hi)⟩⟩

structure Short (K t : ℝ) : Prop where
  nn : 0 ≤ t
  unit : t ≤ 1
  bound : K^10 * t^(1/5:ℝ) ≤ 1

theorem Short.mono (h : Short K t) (hu : 0 ≤ u) (hut : u ≤ t) : Short K u :=
  ⟨hu,hut.trans h.unit,(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hut (by norm_num))
    (Even.pow_nonneg (by decide : Even 10) _)).trans h.bound⟩

theorem Short.small (h : Short K t) (k : Scale K) {n : ℕ} (hn : n ≤ 10)
    {p : ℝ} (hp : 1/5 ≤ p) : K^n * t^p ≤ 1 := by
  have := k.pos
  rcases h.nn.eq_or_lt with hz | hz
  · rw [← hz,Real.zero_rpow (by linarith : p ≠ 0),mul_zero]
    exact zero_le_one
  exact le_trans (mul_le_mul (pow_le_pow_right₀ k.one hn)
    (Real.rpow_le_rpow_of_exponent_ge hz h.unit hp)
      (Real.rpow_nonneg h.nn _) (by positivity)) h.bound

theorem Short.swap (h : Short K t) (k : Scale K) (ht : 0 < t)
    {p q : ℝ} {n : ℕ} (hn : n ≤ 10) (hp : 1/5 ≤ p-q) : K^n * t^p ≤ t^q := by
  have hh := h.small k hn hp
  rw [Real.rpow_sub ht,← mul_div_assoc,div_le_one (by positivity)] at hh
  exact hh

theorem split_norm (f g : Data N) : ‖f‖ ≤ ‖f-g‖ + ‖g‖ := by
  simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub f g 0

theorem Short.correction (h : Short K t) (k : Scale K) (ht : 0 < t)
    (hc : SmallCorrection (f-g) t (K^4)) (hg : ‖g‖ ≤ 2*K*t^(-53/200:ℝ)) :
    ‖f‖ ≤ K^2*t^(-53/200:ℝ) := by
  have hh := (hc.value ht).trans
    (h.swap k ht (q := -53/200) (by norm_num) (by norm_num))
  refine (split_norm f g).trans ((add_le_add hh hg).trans ?_)
  rw [show ∀ x : ℝ, x + 2*K*x = (1+2*K)*x by intro x; ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [k.large]) (by positivity)

theorem Short.gradient (h : Short K t) (k : Scale K) (ht : 0 < t)
    (hc : SmallCorrection (f-g) t (K^4)) (hg : Slope g (2*K*t^(-153/200:ℝ))) :
    Slope f (K^2*t^(-153/200:ℝ)) := by
  have hh := (hc.gradient ht).mono
    (h.swap k ht (q := -153/200) (by norm_num) (by norm_num))
  have he := hh.add hg
  rw [sub_add_cancel] at he
  refine he.mono ?_
  rw [show ∀ x : ℝ, x + 2*K*x = (1+2*K)*x by intro x; ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [k.large]) (by positivity)

theorem prepared_mesh (h : Prepared (stencil N) f K) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖P N t f‖ ≤ 2*K*mesh N^(-53/100:ℝ) := by
  refine (h.value_mesh ht ht').trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two h.nn))
  rw [length_sq N ht]
  have hm := mesh_pos N
  refine (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hm)
    (le_add_of_nonneg_left ht) (by norm_num : (-53/200:ℝ) ≤ 0)).trans_eq ?_
  rw [square_weight hm]
  norm_num

theorem Short.physical (h : Short K (mesh N)) (k : Scale K) (ht : 0 ≤ t)
    (hc : SmallCorrection (f-g) t (K^4)) (hg : ‖g‖ ≤ 2*K*mesh N^(-53/100:ℝ)) :
    mesh N * ‖f‖ ≤ K⁻¹ := by
  have hm := mesh_pos N
  have hk := k.pos
  have hh := (hc.physical ht).trans
    (h.swap k hm (q := -53/100) (by norm_num) (by norm_num))
  have he : ‖f‖ ≤ K^2*mesh N^(-53/100:ℝ) := by
    refine (split_norm f g).trans ((add_le_add hh hg).trans ?_)
    rw [show ∀ x : ℝ, x + 2*K*x = (1+2*K)*x by intro x; ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [k.large]) (by positivity)
  refine (mul_le_mul_of_nonneg_left he hm.le).trans ?_
  rw [← one_div,le_div_iff₀ hk]
  have hs := h.small k (n := 3) (by norm_num) (p := 1 + -53/100) (by norm_num)
  rw [Real.rpow_add hm,Real.rpow_one] at hs
  convert hs using 1
  ring

theorem Short.start (h : Short K (mesh N)) (k : Scale K) (hd : Prepared (stencil N) f K) :
    mesh N * ‖f‖ ≤ K⁻¹ := by
  have hg := prepared_mesh hd le_rfl zero_le_one
  rw [P_zero] at hg
  refine h.physical k (t := 0) le_rfl ?_ hg
  intro a _
  rw [sub_self,weighted_zero]
  exact by positivity

end KS.SpatialFlow.Local
