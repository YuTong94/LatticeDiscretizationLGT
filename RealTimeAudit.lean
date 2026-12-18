import KSRefinement.RealTime
import ProofDependencies

/-!
# Checks specific to the real-time statement

Run with `lake env lean -DwarningAsError=true RealTimeAudit.lean`.
These tests use the public module with only the physical data as inputs.
-/

open KS KS.RealTime Real Filter
open scoped InnerProductSpace

section Statement
variable {N m : ℕ} [NeZero N] (p : PhysicalParameters N)

-- The sign and the physical spectrum in exp(-itH).
example (n : ℕ) (t : ℝ) (i : ℕ) :
    (energy p.model n).U t ((p.model.spectrum n).basis i) =
      Complex.exp (-((t:ℂ) * Complex.I) * ((p.model.spectrum n).energy i : ℂ)) •
        (p.model.spectrum n).basis i := (energy p.model n).U_basis _ _

-- Two possibly different operators keep their order at arbitrary times.
example (γ : Fin 2 → Wilson.Rectangle) (n : ℕ) (b d : Basis p.model n) (t : Fin 2 → ℝ) :
    timeTrace p γ n b d t =
      (∑' k, ⟪b k, p.model.gibbsOperator n
        (((energy p.model n).U (-t 0) * p.model.insertionOperator [γ 0] n *
            (energy p.model n).U (t 0) *
          ((energy p.model n).U (-t 1) * p.model.insertionOperator [γ 1] n *
            (energy p.model n).U (t 1))) (b k))⟫_ℂ) /
      (∑' k, ⟪d k, p.model.gibbsOperator n (d k)⟫_ℂ) := by
  have he : List.finRange 2 = [0,1] := by decide
  simp only [timeTrace_formula,he,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

-- The spectral formula uses t₁ - t₂ with no assumption about its sign.
example (γ : Fin 2 → Wilson.Rectangle) (n : ℕ) (b d : Basis p.model n) (t : Fin 2 → ℝ) :
    timeTrace p γ n b d t =
      (ensemble p.model γ n).twoPoint 0 1 (imaginary (t 0 - t 1)) := by
  have he : List.finRange 2 = [0,1] := by decide
  rw [twoPoint_thermal p.model γ n 0 1 (t 0) (t 1) b d]
  simp only [timeTrace,orderedList,he,List.map_cons,List.map_nil]

-- The public theorem applies to three loops with arbitrary times and only
-- two logarithms. The basis of each trace can be chosen independently.
example (γ : Fin 3 → Wilson.Rectangle) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ n' ≥ n,
      ∀ b d : Basis p.model n, ∀ b' d' : Basis p.model n',
        (⨆ t : {t : Fin 3 → ℝ | ∀ j, |t j| ≤ H},
          ‖timeTrace p γ n b d t - timeTrace p γ n' b' d' t‖) ≤
          C * exp (-c * (log (log (p.L/(p.a₀/2^n)))) ^ (1/100000000000:ℝ)) := by
  obtain ⟨_,_,_,_,h⟩ := theorem_real_time N p.G p.L p.β p.a₀ p.coupling_pos
    p.length_pos p.beta_pos p.spacing_pos p.grid 3 γ
  obtain ⟨C,c,hC,hc,n₀,hn⟩ := (h H hH).2
  exact ⟨C,c,hC,hc,n₀,fun n h₀ n' h' b d => (hn n h₀ b d).1 n' h'⟩

-- Both the lattice and continuum specializations recover equal time.
example (γ : Fin m → Wilson.Rectangle) (n : ℕ) (b d : Basis p.model n) (s : ℝ) :
    timeTrace p γ n b d (fun _ => s) = Paper.thermal p ((List.finRange m).map γ) n b d ∧
    RealTime.limitValue p γ (fun _ => s) = (p.limitValue ((List.finRange m).map γ) : ℂ) := by
  rw [timeTrace_eq,value_diagonal,Paper.thermal_eq]
  exact ⟨rfl,limit_diagonal p γ s⟩

-- The total time can equal β, including a second insertion on the closing slice.
example (γ : Fin 2 → Wilson.Rectangle) (T n : ℕ) [NeZero T] :
    let l : EndList (Fin 2) := [(0,0),(1,T*2^n)]
    Gibbs.HasTrace (euclideanOperator p.model γ T n l)
      (((samples p.model γ n T 1).expect ((p.model.lattice T).laws n).μ [] l : ℂ) *
        ((ensemble p.model γ n).Z : ℂ)) :=
  euclidean_trace p.model γ T n _ (by simp [steps])

-- The limit is global and uniform on every box, for arbitrary basis sequences.
example (γ : Fin m → Wilson.Rectangle) (b d : ∀ n, Basis p.model n) :
    ∃ v : (Fin m → ℝ) → ℂ, Continuous v ∧ ∀ H : ℝ, 0 ≤ H →
      TendstoUniformlyOn (fun n => timeTrace p γ n (b n) (d n)) v atTop
        {t | ∀ j, |t j| ≤ H} :=
  ⟨_,continuous_limit p γ,fun _ hH => uniform_trace p γ b d hH⟩

-- Both inequalities have the same bound. There are no inputs about
-- time regularity, Euclidean probabilities, spectra or constructed fields.
example (γ : Fin m → Wilson.Rectangle) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ n' ≥ n,
      ∀ b d : Basis p.model n, ∀ b' d' : Basis p.model n',
      ∀ t : Fin m → ℝ, (∀ j, |t j| ≤ H) →
        max ‖timeTrace p γ n b d t - timeTrace p γ n' b' d' t‖
          ‖timeTrace p γ n b d t - RealTime.limitValue p γ t‖ ≤
          C * exp (-c * (log^[1 + m/2] (p.L/(p.a₀/2^n))) ^ (1/100000000000:ℝ)) := by
  obtain ⟨C,c,hC,hc,n₀,h⟩ := trace_bound p γ hH
  exact ⟨C,c,hC,hc,n₀,fun n hn n' hn' b d b' d' t ht =>
    max_le ((h n hn b d).1 n' hn' b' d' t ht) ((h n hn b d).2 t ht)⟩

example (x : ℝ) :
    log^[1+2/2] x = log (log x) ∧ log^[1+3/2] x = log (log x) ∧
    log^[1+4/2] x = log (log (log x)) ∧ log^[1+5/2] x = log (log (log x)) :=
  ⟨rfl,rfl,rfl,rfl⟩

end Statement

-- The same nodes and coefficients work on every system with the endpoint
-- estimates. The only time argument of the coefficients is the real gap.
example {D H K d u₀ : ℝ} (hD : 0 < D) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hd : 0 < d) (hu : 0 < u₀) :
    ∀ᶠ N : ℕ in atTop, ∀ δ : ℝ, 0 < δ → N*δ ≤ min (D/6) 1 →
      ∃ s : Fin N → ℕ, (∀ i, D/3 ≤ s i*δ ∧ s i*δ ≤ 2*D/3) ∧
        (∀ i j, i ≠ j → D/(6*N) ≤ |s i*δ-s j*δ|) ∧
        ∀ t : ℝ, |t| ≤ H → ∃ c : Fin N → ℂ, (∑ i, ‖c i‖) ≤ exp (41*N) ∧
          ∀ {α : Type} (S : RealTime.System α) (m : ℕ), EndpointControl S m D δ K d u₀ →
          ∀ (l : EndList α) (a : α), Short δ D l → l.length < m →
            let v := S.A a (S.vec δ l)
            ‖S.L.U t v - ∑ i, c i • S.L.move (s i*δ:ℝ) v‖ ≤
              (K+6)*exp (-Sampling.boundaryRate d * (log N)^(1/100000000000:ℝ)) := by
  filter_upwards [Sampling.endpoint_samples hD hH hK hd hu] with N hn δ hδ hf
  obtain ⟨F,ha⟩ := hn δ hδ hf
  refine ⟨F.step,F.interior,F.separated,fun t ht => ⟨F.coeff t ht,F.cost t ht,?_⟩⟩
  intro α S m h l a hl hm
  exact ha S m h t ht l a hl hm

open Lean

#print axioms KS.RealTime.theorem_real_time
#print axioms KS.RealTime.direct_refinement
#print axioms KS.RealTime.twoPoint_bound

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let (main, used) ← ofExcept (proofDependencies env #[`KS.RealTime.theorem_real_time])
  for n in #[`KS.RealTime.thermal_eq, `KS.RealTime.transfer_pair,
      `KS.RealTime.common_expectations, `KS.RealTime.time_modulus,
      `KS.Reconstruction.retained_time, `KS.SpatialFlow.Local.heat_to_loops,
      `KS.RealTime.Transfer.word_displacement, `KS.RealTime.Transfer.endpoint,
      `KS.RealTime.Sampling.coefficients, `KS.RealTime.Sampling.endpoint_samples,
      `KS.RealTime.Sampling.total_error, `KS.RealTime.Sampling.total_bound,
      `KS.RealTime.Sampling.ordered_samples, `KS.RealTime.continuous_limit] do
    unless main.contains n do
      throwError "Missing step in the real-time proof {n}"
  let (direct, scalar) ← ofExcept (proofDependencies env #[`KS.RealTime.direct_refinement])
  unless direct.contains `KS.RealTime.ordered && direct.contains `KS.RealTime.grid_pair do
    throwError "Missing the direct scalar continuation proof"
  if main.contains `KS.RealTime.ordered || direct.contains `KS.RealTime.Sampling.endpoint_samples then
    throwError "The two general continuation proofs are no longer separate"
  let (two, spectral) ← ofExcept (proofDependencies env #[`KS.RealTime.twoPoint_bound])
  for n in #[`KS.RealTime.Ensemble.spectral_deficit, `KS.RealTime.Ensemble.displacement,
      `KS.RealTime.twoPoint_grid, `KS.RealTime.euclidean_trace, `KS.RealTime.time_modulus] do
    unless two.contains n do
      throwError "Missing step in the spectral proof {n}"
  if two.contains `KS.RealTime.ordered || two.contains `KS.RealTime.Sampling.ordered_samples then
    throwError "The spectral proof uses the general induction"
  -- Follow the project's check for the optional response estimates in §11.
  let optional := #[`KSRefinement.Response, `KSRefinement.Tilt, `KSRefinement.RoundedResponse,
    `KSRefinement.ResponseTV, `KSRefinement.Interpolation, `KSRefinement.ResponseConvergence]
  let check (n : Name) := do
    if main.contains n || direct.contains n || two.contains n then
      throwError "Unexpected dependency on the optional response estimates at {n}"
  for m in env.header.moduleNames, data in env.header.moduleData do
    if optional.contains m then
      for c in data.constants do
        check c.name
  check `KS.Model.response_trace_refinement
  check `KS.PhysicalParameters.response_trace_refinement
  for n in (used.union spectral).union scalar do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  logInfo "Verified physical trace, time increments and Euclidean comparison."
  logInfo "Verified both the sample and direct scalar proofs for arbitrary product length."
  logInfo "Verified the independent spectral proof for two insertions."
  logInfo "All three proofs are independent of the optional response estimates."
