import KSRefinement.Assembly
import KSRefinement.Bounds
import KSRefinement.Transfer
import KSRefinement.FlowGauge

/-!
# Dyadic comparison using a single transfer step and the Wilson ODE

An initial temporal count T may be odd. At every positive refinement level
there is a midpoint on the time circle, which is enough for the entire tail
of the comparison. No hypothesis on the time-zero marginal is needed.
-/

noncomputable section
namespace KS
open Wilson Real Filter Topology

variable {N T : ℕ} [NeZero N] [NeZero T] {a₀ β : ℝ}

/-- Construct the physical flow for each positive spacing, including its
measurability and equivariance, from the plaquette energy. -/
def Lattice.ofLaws (ha : 0 < a₀) (laws : ∀ n : ℕ, SlabLaw (N * 2^n) (T * 2^n)) :
    Lattice N T := by
  have h (n : ℕ) := Energy.exists_continuous_flow (N * 2^n)
    (show 0 < a₀ / 2^n by positivity)
  choose Φ sol cont using h
  exact ⟨a₀, ha, laws, Φ, sol, fun n => (sol n).equivariant,
    fun n t => (cont n t).measurable⟩

/-- The choice of solution does not affect any physical time. -/
theorem Lattice.flow_unique (D E : Lattice N T) (h : D.a₀ = E.a₀)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : D.flow n t = E.flow n t := by
  funext U
  have he := E.solution n
  rw [← h] at he
  exact Energy.trajectory_unique _ (fun s => D.flow n s U) (fun s => E.flow n s U)
    ((D.solution n).initial U |>.trans (he.initial U).symm)
    ((D.solution n).ode U) (he.ode U) ht

variable {D : Lattice N T} {S : ∀ n : ℕ, SpectralData (N * 2^n)}

/-- The dyadic time count supplies both halves, with no divisibility condition on T. -/
theorem transfer_eq (heat : ∀ n, Transfer (S n) β (D.laws n)) (γ : List Rectangle)
    {n : ℕ} (hn : 1 ≤ n) : thermal D β S γ n = (D.family γ).correlation n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have ht : T * 2^(k+1) = T * 2^k + T * 2^k := by rw [pow_succ, ← mul_assoc, mul_two]
  exact ((heat _).heatDiagonal ht).diagonal.gibbs_eq
    (measurable_observable _ (D.measurable _) _) (abs_observable_le_one _ _)

/-- Transfer an eventual comparison to the normalized energy series.
Both endpoints of each pair lie beyond the first refinement. -/
theorem transfer_convergence (heat : ∀ n, Transfer (S n) β (D.laws n))
    {γ : List Rectangle} (W : Construction D γ) :
    ∃ C : ℝ, Conclusion N (thermal D β S γ) C W.param.c := by
  obtain ⟨C,h⟩ := wilson_convergence D γ W.estimates
  refine ⟨C, PairBound.finish ?_ h.C_pos h.c_pos⟩
  filter_upwards [h.comparison, eventually_ge_atTop 1] with n hp hn m hnm
  rw [transfer_eq heat γ hn, transfer_eq heat γ (hn.trans hnm)]
  exact hp m hnm

/-- The two rates of §1.3 and absolute summability refer to the same limit. -/
def RefinementBound (R : ℕ → ℝ) (L a₀ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ CauchySeq R ∧
    ∃ v : ℝ, Tendsto R atTop (𝓝 v) ∧
      Summable (fun n => |R n - v|) ∧ Summable (fun n => |R n - R (n+1)|) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let a := a₀ / 2 ^ n
        (∀ m ≥ n, |R n - R m| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ))) ∧
        |R n - v| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ))

theorem Conclusion.refinement {R : ℕ → ℝ} {C c L : ℝ} (h : Conclusion N R C c)
    (hL : 0 < L) (ha : 0 < a₀) (hgrid : L / a₀ = (N : ℝ)) :
    RefinementBound R L a₀ := by
  obtain ⟨v,hv,hp⟩ := h.physical hL ha hgrid
  obtain ⟨w,hw,h₁,h₂⟩ := h.absolute_errors (NeZero.pos N)
  obtain rfl := tendsto_nhds_unique hv hw
  exact ⟨C,c,h.C_pos,h.c_pos,h.cauchy,_,hv,h₁,h₂,hp⟩

/-- Conditional (P) using only single-slab spectral data and the multiscale construction. -/
theorem transfer_P {L : ℝ} (hL : 0 < L) (hgrid : L / D.a₀ = (N : ℝ))
    (heat : ∀ n, Transfer (S n) β (D.laws n)) {γ : List Rectangle}
    (W : Construction D γ) : RefinementBound (thermal D β S γ) L D.a₀ := by
  obtain ⟨_,h⟩ := transfer_convergence heat W
  exact h.refinement hL D.positive hgrid

/-- The spectral connected two-loop correlation uses the same thermal law for
both insertions. Overlapping rectangles and unequal positive times are allowed. -/
theorem transfer_connected {L : ℝ} (hL : 0 < L) (hgrid : L / D.a₀ = (N : ℝ))
    (heat : ∀ n, Transfer (S n) β (D.laws n)) (r s : Rectangle)
    (hr : Construction D [r]) (hs : Construction D [s]) (hp : Construction D [r,s]) :
    RefinementBound (fun n => thermal D β S [r,s] n -
      thermal D β S [r] n * thermal D β S [s] n) L D.a₀ := by
  obtain ⟨_,_,h⟩ := connected_wilson D r s hr.estimates hs.estimates hp.estimates
  refine Conclusion.refinement (N := N) (PairBound.finish ?_ h.C_pos h.c_pos)
    hL D.positive hgrid
  filter_upwards [h.comparison, eventually_ge_atTop 1] with n hpair hn m hnm
  simpa only [transfer_eq heat _ hn, transfer_eq heat _ (hn.trans hnm)] using hpair m hnm

end KS
