import KSRefinement.ReconstructionBound

/-!
# Extension to the full complex strip

Each real part is reduced into a closed fundamental interval. The alias
permutation handles points that lie on different sides of the boundary.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Metric Real Cover

def tube (R : ℝ) (z : Point) := ∀ i, |(z i).im| < R

structure Regular (R : ℝ) (F : Point → ℂ) : Prop where
  pos : 0 < R
  periodic : ∀ z k, F (z + period k) = F z
  holo : ∀ z, tube R z → DifferentiableAt ℂ F z

variable {N : ℕ} {θ : Momentum} {z : Point} {c R A : ℝ} {x y : Site} {F G : Point → ℂ}

theorem tube_center (hR : 0 < R) (θ : Momentum) : tube R (center θ) :=
  fun i => by simp [center,hR]

theorem tube_reduce (hR : 0 < R) (h : tube R z) :
    ∃ (θ : Momentum) (k : Site), (∀ i, |θ i| ≤ π) ∧ z - period k ∈ ball (center θ) R := by
  choose k hk using fun i => (existsUnique_sub_zsmul_mem_Ico
    (by positivity : 0 < 2*π) (z i).re (-π)).exists
  let θ := fun i => (z i).re - k i • (2*π)
  refine ⟨θ,k,?_,?_⟩
  · intro i
    exact abs_le.mpr ⟨(hk i).1,(hk i).2.le.trans (by linarith)⟩
  rw [mem_ball,dist_eq_norm,pi_norm_lt_iff hR]
  intro i
  have he : ((z - period k - center θ) i) = ((z i).im:ℂ)*Complex.I := by
    simp only [period,center,θ,Pi.sub_apply,zsmul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_intCast,Complex.ofReal_ofNat]
    linear_combination -(Complex.re_add_im (z i))
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact h i

theorem Regular.of_box (hr : 0 < R) (hp : ∀ z k, F (z + period k) = F z)
    (ha : ∀ (θ : Momentum), (∀ i, |θ i| ≤ π) → ∀ u ∈ ball (center θ) R,
      DifferentiableAt ℂ F u) : Regular R F := by
  refine ⟨hr,hp,?_⟩
  intro z hz
  obtain ⟨θ,k,ht,hu⟩ := tube_reduce hr hz
  have hh : F = fun w => F (w - period k) := by
    funext w
    simpa using hp (w - period k) k
  rw [hh]
  exact (ha θ ht _ hu).comp z (differentiableAt_id.sub_const _)

theorem Regular.bound (hf : Regular R F)
    (hb : ∀ (θ : Momentum), (∀ i, |θ i| ≤ π) → ∀ u ∈ ball (center θ) R, ‖F u‖ ≤ A)
    (hz : tube R z) : ‖F z‖ ≤ A := by
  obtain ⟨θ,k,ht,hu⟩ := tube_reduce hf.pos hz
  have hh := hb θ ht _ hu
  rwa [← hf.periodic _ k,sub_add_cancel] at hh

theorem Regular.sub (hf : Regular R F) (hg : Regular R G) :
    Regular R (fun z => F z - G z) :=
  ⟨hf.pos,fun z k => by rw [hf.periodic,hg.periodic],
    fun z hz => (hf.holo z hz).sub (hg.holo z hz)⟩

theorem Regular.mul (hf : Regular R F) (hg : Regular R G) :
    Regular R (fun z => F z * G z) :=
  ⟨hf.pos,fun z k => by rw [hf.periodic,hg.periodic],
    fun z hz => (hf.holo z hz).mul (hg.holo z hz)⟩

theorem center_continuous : Continuous center :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

theorem Regular.continuous (hf : Regular R F) : Continuous (fun θ => F (center θ)) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (hf.holo _ (tube_center hf.pos θ)).continuousAt.comp (center_continuous.continuousAt)

theorem character_regular (hr : 0 < R) (y : Site) : Regular R (fun z => character z y) := by
  refine ⟨hr,?_,?_⟩
  · intro z k
    apply prod_congr rfl
    intro i _
    have he : Complex.exp ((z + period k) i * Complex.I) = Complex.exp (z i * Complex.I) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      exact ⟨k i,by simp only [period,Pi.add_apply]; ring⟩
    rw [he]
  intro z _
  have hh (i : Dir) : Differentiable ℂ (fun z : Point => Complex.exp (z i * Complex.I) ^ y i) :=
    ((differentiable_apply i).mul_const _).cexp.zpow (Or.inl fun _ => Complex.exp_ne_zero _)
  simp only [character,Fin.prod_univ_three]
  exact (((hh 0).mul (hh 1)).mul (hh 2)) z

theorem reconstruct_regular (hc : 0 < c) (hN : 0 < N) (x : Site) (i : Dir) (v : Vector) :
    Regular (width c) (reconstruct N c x i v) :=
  Regular.of_box (width_pos hc) (reconstruct_periodic hN _ _ _ _)
    (fun _ hθ _ h => reconstruct_holo hc hN hθ h x i v)

theorem slope_regular (hc : 0 < c) (hN : 0 < N) (x : Site) (i j : Dir) (v : Vector) :
    Regular (width c) (slope N c x i j v) :=
  Regular.of_box (width_pos hc) (slope_periodic hN _ _ _ _ _)
    (fun _ hθ _ h => slope_holo hc hN hθ h x i j v)

end KS.Strip
