import KSRefinement.HaarScale
import KSRefinement.TrackKernelOrder

/-!
# The short slab formula with the numerical Haar prefactor

Use a dimensionless coupling h and aspect s. The true kernel is
evaluated at physical time a s. No volume-dependent normalization
is discarded in the logarithmic estimate.
-/
noncomputable section
namespace KS.Paper
open Wilson Energy Real Cube Microscopic Microscopic.WKB
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a s h d : ℝ}

/-- The Casimir metric has volume 16π² on one copy of SU(2). -/
theorem prefactor (N : ℕ) [NeZero N] (hd : LinkBox d) (hh : 0 < h) (hs : 0 < s) :
    exp (Collar.normLog N d h s) =
      (16*π^2)^(Micro.edges N) * (2*π*(h*s))^(-(3*(Micro.edges N:ℝ))/2) := by
  have h₁ : 0 < 16*π^2 := by positivity
  have h₂ : 0 < 2*π*(h*s) := by positivity
  have hm : Collar.dimension N = 3*(Micro.edges N:ℝ) := by
    rw [Collar.dimension,Fintype.card_prod,Fintype.card_fin,Micro.edges]
    push_cast
    ring
  rw [Collar.normLog,hm,hd.scale_exact,Real.log_inv,rpow_def_of_pos h₂,
    ← Real.exp_log (pow_pos h₁ (Micro.edges N)),log_pow,← exp_add]
  unfold Micro.edges
  congr 1
  ring

/-- The order-J candidate, including the diagonal normalization for
probability Haar. The explicit phase and all coefficients are evaluated
at the same pair of endpoints. -/
def slab (J : ℕ) (h s : ℝ) (U V : Config N) : ℝ :=
  (16*π^2)^(Micro.edges N) * (2*π*(h*s))^(-(3*(Micro.edges N:ℝ))/2) *
    exp (-((Microscopic.Path.fields U).action U s V) / h +
      ∑ j ∈ Finset.range (J+1), h^j * (Microscopic.Path.fields U).coeff U j s V)

theorem slab_eq (J : ℕ) (hd : LinkBox d) (hg : 0 < G) (ha : 0 < a) (hs : 0 < s)
    (U V : Config N) :
    Fields.parametrix J d G a s Microscopic.Path.fields U V = slab J (G*a) s U V := by
  have hp : 0 < Fields.parametrix J d G a s Microscopic.Path.fields U V := exp_pos _
  rw [← exp_log hp,Fields.parametrix_log _ _ ha,slab,← prefactor N hd (mul_pos hg ha) hs,
    ← exp_add]
  unfold value series terms
  congr 1
  ring

/-- (K1) in dimensionless variables. The chart is specified by a closed
bound on the relative cost of each link. The order may be zero. -/
theorem K1 (J : ℕ) :
    ∃ c r h₀ C γ : ℝ, 0 < c ∧ 0 < r ∧ 0 < h₀ ∧ 0 < C ∧ 0 < γ ∧
    ∀ (N : ℕ) [NeZero N] (G a s : ℝ), 0 < G → 0 < a → 0 < s → s ≤ c → G*a ≤ h₀ →
    ∀ (K : Hamiltonian.Heat N G a) (U V : Config N), (∀ x i, Micro.localCost U V x i ≤ r) →
      0 < slab J (G*a) s U V ∧
      |log (K.kernel (a*s) U V / slab J (G*a) s U V)| ≤
        C * (Micro.edges N:ℝ) * (((G*a)*s)^(J+1) + exp (-γ/((G*a)*s))) := by
  obtain ⟨d,hd,H⟩ := Microscopic.Path.short_kernel_all_orders
  obtain ⟨c,r,ε,C,γ,hc,hr,he,hC,hγ,hk⟩ := H J
  refine ⟨min c 1,r/2,ε,C,γ,by positivity,by positivity,he,hC,hγ,?_⟩
  intro N _ G a s hg ha hs ht hz K U V hv
  have hτ : G*(a*s) ≤ ε := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_pos hg ha).le (le_min_iff.mp ht).2).trans hz
  have h := hk N G a s hg ha hs (le_min_iff.mp ht).1 hτ K U V
    (fun x i => (hv x i).trans_lt (half_lt_self hr))
  rw [slab_eq J hd hg ha hs,← mul_assoc G a s] at h
  have hm : (Micro.edges N : ℝ) = 2*(N:ℝ)^2 := by
    rw [Micro.edges_card]
    push_cast
    ring
  rwa [hm]

end KS.Paper
