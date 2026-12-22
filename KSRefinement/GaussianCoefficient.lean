import KSRefinement.EnergyArray

/-!
# The Gaussian degree in the Taylor hierarchy

This is an actual weighted coefficient array on the infinite lattice.
Both the bound and the comparison are uniform in the two preliminary
dyadic ratios, the common grouping factor and the depth.
-/

noncomputable section
namespace KS.SlabTime
open Iteration Rooted Real
open Cover (Component Edge)

variable {c μ p : ℝ} {M N s : ℕ} {ι : Type}

theorem gaussian_mass (hc : Short c) (hN : 0 < N) (hm : 0 < μ) (hg : μ < exponent c) :
    Mass (fun x => |encode μ (rooted N c 0) x|) (cost (densityCost c) (exponent c - μ)) := by
  apply encode_mass hm.le hg (densityCost_pos hc.1).le
  intro a b
  simpa only [sub_zero,Cover.edgeRadius] using rooted_bound hc hN 0 a b

def coefficient (hc : Short c) (hN : 0 < N) (hm : 0 < μ) (hg : μ < exponent c) :
    Coeff Component 2 :=
  ⟨encode μ (rooted N c 0),memℓp_gen (by simpa using (gaussian_mass hc hN hm hg).summable)⟩

theorem coefficient_apply (hc : Short c) (hN : 0 < N) (hm : 0 < μ) (hg : μ < exponent c)
    (x : List₂) : coefficient hc hN hm hg x = encode μ (rooted N c 0) x := rfl

theorem coefficient_symmetric (hc : Short c) (hN : 0 < N) (hm : 0 < μ) (hg : μ < exponent c) :
    Symmetric (coefficient hc hN hm hg) :=
  encode_symm (rooted_comm N c 0) μ

theorem coefficient_probe (hc : Short c) (hN : 0 < N) (hm : 0 < μ) (hg : μ < exponent c)
    (x : List₂) :
    form hm 0 Cover.radius 2 (coefficient hc hN hm hg) (fun i => lp.single ⊤ (x i) 1) =
      scalar (rooted N c 0) (x 0) (x 1) := by
  rw [probe,coefficient_apply,encode,mul_comm,inv_mul_cancel_left₀
    (Rooted.weight_pos _ _ _).ne']

theorem coefficient_bound (hc : Short c) (hN : 0 < N) (hm : 0 < μ) (hg : μ < exponent c) :
    ‖coefficient hc hN hm hg‖ ≤ cost (densityCost c) (exponent c - μ) := by
  rw [norm_array]
  exact (gaussian_mass hc hN hm hg).bound

theorem coefficient_comparison (hc : Short c) (hs : 0 < s) (hp : 0 < p) (hu : p < 1/4)
    (hm : 0 < μ) (hg : μ < exponent c) (hd : μ < exponent c * (1-4*p)) (m k l : ℕ) :
    ‖coefficient hc (by positivity : 0 < 2^k*s^m) hm hg -
      coefficient hc (by positivity : 0 < 2^l*s^m) hm hg‖ ≤
      cost (compareCost c p) (exponent c * (1-4*p) - μ) * ((s:ℝ)^(-p))^m := by
  have hF (a b : Edge) :
      |(rooted (2^k*s^m) c 0 - rooted (2^l*s^m) c 0) a b| ≤
        compareCost c p * ((s:ℝ)^(-p))^m *
        exp (-(exponent c * (1-4*p)) * (Cover.edgeRadius a + (Cover.edgeRadius b:ℝ))) := by
    simpa only [Pi.sub_apply,sub_zero,Cover.edgeRadius] using! rooted_comparison hc hs hp hu m k l 0 a b
  have hh := encode_mass hm.le hd
    (mul_nonneg (compareCost_nonneg hc.1 p) (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) m))
    hF
  rw [cost_mul] at hh
  rw [norm_array]
  simp only [FunLike.coe_sub,Pi.sub_apply,coefficient_apply,encode_sub]
  exact hh.bound

def sequence (hc : Short c) (hs : 0 < s) (hm : 0 < μ) (hg : μ < exponent c)
    (d : ι → ℕ) (a : ι) (m : ℕ) :=
  coefficient hc (by positivity : 0 < 2^d a*s^m) hm hg

theorem uniform (hc : Short c) (hs : 0 < s) (hm : 0 < μ) (hg : μ < exponent c)
    (d : ι → ℕ) : UniformRate 1 (sequence hc hs hm hg d) := by
  refine ⟨_,cost_nonneg (densityCost_pos hc.1).le (exponent c - μ),fun a m => ?_⟩
  rw [one_pow,mul_one]
  exact coefficient_bound hc _ hm hg

theorem uniform_difference (hc : Short c) (hs : 0 < s) (hm : 0 < μ) (hg : μ < exponent c)
    (hd : μ < exponent c / 2) (d : ι × Bool → ℕ) :
    UniformRate (rate s) (fun a m =>
      sequence hc hs hm hg d (a,false) m - sequence hc hs hm hg d (a,true) m) := by
  have he : μ < exponent c * (1-4*(1/8)) := by linarith only [hd]
  refine ⟨_,cost_nonneg (compareCost_nonneg hc.1 (1/8)) (exponent c * (1-4*(1/8))-μ),?_⟩
  intro a m
  exact coefficient_comparison hc hs (by norm_num : (0:ℝ) < 1/8) (by norm_num) hm hg he m
    (d (a,false)) (d (a,true))

end KS.SlabTime
