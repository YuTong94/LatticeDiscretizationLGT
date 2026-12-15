import KSRefinement.HeatMixedBounds

/-!
# The pointwise heat kernel estimate following (T4)

The constant depends only on the numbers of signed spatial differences
and time derivatives and on the prescribed decay power.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U V C D : ℝ}
  {F G : Op N}


theorem iterated_kernel_bound {l : List (Vertex N)} (hl : Steps l)
    (hu : 0 ≤ u) (ht : u ≤ 1) (k m : ℕ) (x y : Vertex N) :
    let U := length N u
    |iteratedDeriv k (fun v => matrix (word l * heat N v) x y) u| ≤
      (mixedCost l.length k * polynomialCost (1/4) m) / U^(l.length + 2*k) *
        (mesh N / U)^2 / (1+separation x y/U)^m := by
  intro U
  have hU : 0 < U := length_pos N hu
  have hC := mixedCost_pos l.length k
  have hxy := separation_nonneg x y
  have h := (timeWord_mixed hl hu ht k).point.polynomial
    (by norm_num) hU (mul_nonneg (div_nonneg hC.le (pow_pos hU _).le) (sq_nonneg _)) m x y
  rw [le_div_iff₀ (by positivity)]
  change |iteratedDeriv k (fun v => matrix (evolve l v) x y) u| * _ ≤ _
  rw [iterated_entry]
  exact h.trans_eq (by unfold U; ring)

/-- The two-dimensional counting measure kernel. No relation between
the derivative orders and the spatial period is needed. -/
theorem uniform_heat_kernel (j k m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (l : List (Vertex N)),
      Steps l → l.length = j → ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ x y : Vertex N,
        let U := length N u
        |iteratedDeriv k (fun v => matrix (word l * heat N v) x y) u| ≤
          C / U^(j + 2*k) * (mesh N / U)^2 / (1+separation x y/U)^(m+4) := by
  refine ⟨mixedCost j k * polynomialCost (1/4) (m+4),
    mul_pos (mixedCost_pos _ _) (polynomialCost_pos (by norm_num) _),?_⟩
  intro N _ l hl hj u hu ht x y
  subst j
  exact iterated_kernel_bound hl hu ht k (m+4) x y

def mixedCovCost (r : ℝ) (j k : ℕ) := mixedCost j k ^ 2 * (1+areaCost (reduced r))

theorem mixedCovCost_pos (hr : 0 < r) (j k : ℕ) : 0 < mixedCovCost r j k :=
  mul_pos (pow_pos (mixedCost_pos j k) _) (add_pos zero_lt_one (areaCost_pos (reduced_pos hr)))

theorem Decays.iterated {V : Vertex N → Vertex N → ℝ} (hv : Decays V r p C)
    (hr : 0 < r) (hp : mesh N ≤ p) (hC : 0 ≤ C)
    {l : List (Vertex N)} (hl : Steps l) (hu : 0 ≤ u) (ht : u ≤ 1) (k : ℕ) :
    Decays (smoothPair (iteratedDeriv k (evolve l) u) V) (reduced r) (max p (length N u))
      (mixedCovCost r l.length k * C / length N u ^ (2*(l.length+2*k)) *
        (min 1 (p / length N u))^2) := by
  intro x y
  rw [iterated_timeWord]
  have hU := length_pos N hu
  have h := (timeWord_mixed hl hu ht k).mass hU
    (div_nonneg (mixedCost_pos _ _).le (pow_pos hU _).le)
  refine (smooth_overlap hv hr ((mesh_pos N).trans_le hp) hU hC _ x y).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((h x).bound (h y) (reduced_pos hr) hp hU) (mul_nonneg hC (exp_pos _).le)).trans_eq ?_
  rw [mixedCovCost,mul_comm 2 (l.length+2*k),pow_mul,div_pow,profile]
  ring

end KS.SpatialHeat
