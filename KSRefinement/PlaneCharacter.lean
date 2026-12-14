import KSRefinement.SystemSymmetry

/-!
# The characters in fine and coarse lattice units
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Real Metric Cover
open scoped ComplexConjugate

variable {N : ℕ} {θ : Momentum} {z : Point}

def character (z : Point) (y : Site) := ∏ i, Complex.exp (z i * Complex.I) ^ (y i)

def plane (z : Point) (m : Alias N) (x : Site) := ∏ i, wave false z m i ^ (x i)

theorem wave_ne (z : Point) (m : Alias N) (i : Dir) : wave false z m i ≠ 0 :=
  Complex.exp_ne_zero _

theorem wave_inv (z : Point) (m : Alias N) (i : Dir) :
    (wave false z m i)⁻¹ = wave true z m i := by
  simp only [wave,direction,Bool.false_eq_true,↓reduceIte,mul_neg,Complex.exp_neg]

theorem wave_N (hN : 0 < N) (z : Point) (m : Alias N) (i : Dir) :
    wave false z m i ^ N = Complex.exp (z i * Complex.I) := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [wave,← Complex.exp_nat_mul]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨(m i).val,?_⟩
  simp only [momentum,direction,Bool.false_eq_true,↓reduceIte,Int.cast_natCast]
  field_simp
  ring

@[simp] theorem character_zero (z : Point) : character z 0 = 1 := by simp [character]
@[simp] theorem plane_zero (z : Point) (m : Alias N) : plane z m 0 = 1 := by simp [plane]

theorem character_add (z : Point) (x y : Site) :
    character z (x+y) = character z x * character z y := by
  simp only [character,Pi.add_apply,zpow_add₀ (Complex.exp_ne_zero _),prod_mul_distrib]

theorem character_neg (z : Point) (x : Site) : character z (-x) = (character z x)⁻¹ := by
  simp only [character,Pi.neg_apply,zpow_neg,prod_inv_distrib]

@[simp] theorem character_norm (θ : Momentum) (x : Site) : ‖character (center θ) x‖ = 1 := by
  simp [character,center,norm_prod,norm_zpow,Complex.norm_exp_ofReal_mul_I]

theorem plane_add (z : Point) (m : Alias N) (x y : Site) :
    plane z m (x+y) = plane z m x * plane z m y := by
  simp only [plane,Pi.add_apply,zpow_add₀ (wave_ne _ _ _),prod_mul_distrib]

theorem plane_axis (z : Point) (m : Alias N) (i : Dir) (k : ℤ) :
    plane z m (Pi.single i k) = wave false z m i ^ k := by
  simp [plane,Pi.single_apply,apply_ite (fun a : ℤ => _ ^ a)]

theorem plane_step (z : Point) (m : Alias N) (x : Site) (i : Dir) :
    plane z m (step x i) = plane z m x * wave false z m i := by
  rw [step,plane_add,plane_axis,zpow_one]

theorem plane_coarse (hN : 0 < N) (z : Point) (m : Alias N) (y : Site) :
    plane z m (N • y) = character z y := by
  simp only [plane,Pi.smul_apply,nsmul_eq_mul,zpow_mul,zpow_natCast,wave_N hN,character]

theorem plane_relabel {u : Point} (S : Relabel N u z) (m : Alias N) (x : Site) :
    plane z (S.σ m) x = S.φ (plane u m x) := by
  simp only [plane,S.waves,map_prod,map_zpow₀]

theorem plane_holo (m : Alias N) (x : Site) : Differentiable ℂ (fun z => plane z m x) := by
  have h (i : Dir) := (wave_holo false m i).zpow (m := x i) (Or.inl fun z => wave_ne z m i)
  simp only [plane,Fin.prod_univ_three]
  exact ((h 0).mul (h 1)).mul (h 2)

theorem wave_zpow (hN : 0 < N) (h : z ∈ ball (center θ) 1) (m : Alias N) (i : Dir)
    {j : ℤ} (hj : j.natAbs ≤ N) : ‖wave false z m i ^ j‖ ≤ 3 := by
  cases j with
  | ofNat j => simpa using wave_pow hN h false m i (j := j) hj
  | negSucc j =>
    rw [zpow_negSucc,← inv_pow,wave_inv]
    exact wave_pow hN h true m i hj

theorem plane_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1) (m : Alias N)
    {x : Site} (hx : ∀ i, (x i).natAbs ≤ N) : ‖plane z m x‖ ≤ 27 := by
  rw [plane,norm_prod]
  exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => wave_zpow hN h m i (hx i))).trans_eq
    (by norm_num [Dir])

end KS.Strip
