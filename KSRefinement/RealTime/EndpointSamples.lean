import KSRefinement.RealTime.SampleScale
import KSRefinement.RealTime.SampleVectors
import KSRefinement.RealTime.Continuation

/-!
# Common Euclidean samples for the two end vectors

The order of the quantifiers in (12) matters. The nodes and all
coefficients are chosen before the system, the loop family, the previous
Euclidean gaps, and even the number of remaining insertions.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Filter Topology
variable {N m : ℕ} {D δ T K d u₀ : ℝ} {α : Type}

structure Formula (D δ T : ℝ) (N : ℕ) where
  step : Fin N → ℕ
  interior : ∀ i, D/3 ≤ step i*δ ∧ step i*δ ≤ 2*D/3
  separated : ∀ i j, i ≠ j → D/(6*N) ≤ |step i*δ-step j*δ|
  coeff : ∀ t : ℝ, |t| ≤ T → Fin N → ℂ
  cost : ∀ t h, (∑ i, ‖coeff t h i‖) ≤ exp (41*N)

def Formula.apply (F : Formula D δ T N) (S : System α) (t : ℝ) (h : |t| ≤ T)
    (l : EndList α) (a : α) :=
  ∑ i, F.coeff t h i • S.vec δ ((a,F.step i)::l)

def Formula.Accurate (F : Formula D δ T N) (S : System α) (m : ℕ) (η : ℝ) : Prop :=
  ∀ (t : ℝ) (h : |t| ≤ T) (l : EndList α) (a : α), Short δ D l → l.length < m →
    ‖S.L.U t (S.A a (S.vec δ l)) - F.apply S t h l a‖ ≤ η

def eta (K d : ℝ) (N : ℕ) := (K+6)*modulus (boundaryRate d) (log N)

def resolution (D : ℝ) := min (D/6) 1

theorem resolution_pos (hD : 0 < D) : 0 < resolution D := by unfold resolution; positivity

theorem eta_nonneg (hk : 0 ≤ K) (d : ℝ) (N : ℕ) : 0 ≤ eta K d N :=
  mul_nonneg (by positivity) (exp_pos _).le

theorem eta_zero (K : ℝ) (hd : 0 < d) : Tendsto (eta K d) atTop (𝓝 0) := by
  unfold eta
  simpa only [mul_zero,Function.comp_apply] using ((modulus_tendsto (boundaryRate_pos hd)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (K+6)

private theorem formula_at {r : ℝ} (X : Nodes r δ N) (hr : 0 < r)
    (hk : 0 ≤ K) (hn : 64 ≤ innerRate r T*N)
    {k : ℕ} (hu : 0 < k*δ) (hu' : k*δ ≤ r) (hs : 2*(k*δ) ≤ u₀)
    (hp : exp (-(rate r T*N*(k*δ))) ≤ modulus (boundaryRate d) (log N))
    (hb : modulus d (-log (2*(k*δ))) ≤ modulus (boundaryRate d) (log N)) :
    ∃ F : Formula (32*r) δ T N, ∀ {α : Type} (S : System α) (m : ℕ),
      EndpointControl S m (32*r) δ K d u₀ → F.Accurate S m (eta K d N) := by
  have h (t : ℝ) (ht : |t| ≤ T) := X.vector_coefficients hr ht hu hu' hn
  choose c hc ha using h
  have hsep (i j : Fin N) (h : i ≠ j) :
      32*r/(6*N) ≤ |X.step i*δ-X.step j*δ| := by
    have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt i.isLt)
    have hdiff : 1 ≤ |(j.val:ℝ)-i.val| := by
      rcases lt_or_gt_of_ne h with h|h
      · exact (le_sub_iff_add_le'.mpr (by exact_mod_cast (show i.val+1 ≤ j.val from h))).trans
          (le_abs_self _)
      rw [abs_sub_comm]
      exact (le_sub_iff_add_le'.mpr (by exact_mod_cast (show j.val+1 ≤ i.val from h))).trans
        (le_abs_self _)
    have hs' := X.separation i j
    rw [Nodes.point,Nodes.point,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hs'
    rw [div_le_iff₀ (by positivity),mul_comm _ (6*(N:ℝ))]
    exact (le_mul_of_one_le_left (by positivity) hdiff).trans hs'
  let F : Formula (32*r) δ T N := ⟨X.step,X.interior,hsep,c,hc⟩
  refine ⟨F,?_⟩
  intro α S m hend t ht l a hl hm
  let x := S.A a (S.vec δ l)
  obtain ⟨hv,hx⟩ := hend l a hl hm
  have he := hx k hu (by linarith) hs
  have hr' : ‖S.L.U t x-S.L.move ((↑(k*δ:ℝ):ℂ)+imaginary t) x‖ ≤
      K*modulus (boundaryRate d) (log N) := by
    rw [he.1.shift,← map_sub,S.L.U_norm]
    exact he.2.1.trans (mul_le_mul_of_nonneg_left hb hk)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S.L.move (↑(k*δ:ℝ)+imaginary t) x) _).trans ?_
  rw [eta,add_mul]
  exact add_le_add hr' ((ha t ht S x hv).trans (mul_le_mul_of_nonneg_left hp (by norm_num)))

/-- Equation (12) with common grid nodes, a uniform coefficient bound and
the prescribed logarithmic exponent. -/
theorem endpoint_samples (hD : 0 < D) (ht : 0 ≤ T) (hk : 0 ≤ K) (hd : 0 < d)
    (hu₀ : 0 < u₀) :
    ∀ᶠ N : ℕ in atTop, ∀ δ : ℝ, 0 < δ → N*δ ≤ resolution D →
      ∃ F : Formula D δ T N, ∀ {α : Type} (S : System α) (m : ℕ),
        EndpointControl S m D δ K d u₀ → F.Accurate S m (eta K d N) := by
  obtain ⟨r,hr,rfl⟩ : ∃ r : ℝ, 0 < r ∧ D = 32*r :=
    ⟨D/32,by positivity,by ring⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (sample_scale hr ht hd hu₀)] with N hn he δ hδ hf
  obtain ⟨hf',hf₁⟩ := le_min_iff.mp hf
  obtain ⟨X⟩ := nodes_exist hr hδ hn (by linarith only [hf'])
  obtain ⟨k,hu,hs,hs',hp,hb⟩ := he.2 δ hδ hf₁
  exact formula_at X hr hk he.1 hu hs hs' hp hb

end KS.RealTime.Sampling
