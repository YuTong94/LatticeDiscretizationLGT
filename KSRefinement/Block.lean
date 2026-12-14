import KSRefinement.Wilson
import KSRefinement.Euclidean

/-!
# Quaternion block map for a single coarse link

A family of 27 parallel transports with the same endpoints is supplied by the
lattice paths in (B). We use the raw frame, so the central transport is the
straight two-link path. The map is total, including at a vanishing quaternion
sum, and is Borel measurable. All endpoint and reversal laws hold even there.
-/

noncomputable section

namespace KS.Block

open KS.Wilson Finset

/-- In each coordinate the indices 0, 1, 2 stand for −1, 0, 1. -/
abbrev Offset := Fin 3 × Fin 3 × Fin 3

abbrev Words := Offset → SU2

def center : Offset := (1, 1, 1)

def tent (i : Fin 3) : ℝ := if i = 1 then 2 / 4 else 1 / 4

def weight (e : Offset) : ℝ := tent e.1 * (tent e.2.1 * tent e.2.2)

theorem tent_sum : ∑ i, tent i = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [tent, show (2 : Fin 3) ≠ 1 by decide]

theorem weight_sum : ∑ e, weight e = 1 := by
  simp only [weight, Fintype.sum_prod_type, ← Finset.mul_sum, tent_sum, mul_one]

theorem weight_pos (e : Offset) : 0 < weight e := by
  have h (i : Fin 3) : 0 < tent i := by unfold tent; split <;> norm_num
  exact mul_pos (h _) (mul_pos (h _) (h _))

/-- Unnormalized weighted sum in the four-dimensional real vector space. -/
def total (v : Words) : Quaternion ℝ :=
  ∑ e, weight e • (v e : Quaternion ℝ)

theorem continuous_total : Continuous total :=
  continuous_finset_sum (f := fun e (v : Words) => weight e • (v e : Quaternion ℝ))
    univ fun e _ => continuous_const.smul (continuous_subtype_val.comp (continuous_apply e))

theorem norm_unit (g : SU2) : ‖(g : Quaternion ℝ)‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_eq_one, Real.sqrt_one]

private theorem normalized_mem (q : Quaternion ℝ) (h : q ≠ 0) :
    ‖q‖⁻¹ • q ∈ unitary (Quaternion ℝ) := by
  have hn : ‖‖q‖⁻¹ • q‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hq : Quaternion.normSq (‖q‖⁻¹ • q) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
  rw [unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hq]; simp

/-- The fallback is used only at the singular sum. -/
def normalize (q : Quaternion ℝ) (fallback : SU2) : SU2 := by
  classical
  exact if h : q = 0 then fallback else ⟨‖q‖⁻¹ • q, normalized_mem q h⟩

@[simp] theorem normalize_zero (p : SU2) : normalize 0 p = p := by
  simp [normalize]

theorem normalize_val {q : Quaternion ℝ} (p : SU2) (hq : q ≠ 0) :
    (normalize q p : Quaternion ℝ) = ‖q‖⁻¹ • q := by
  simp [normalize, hq]

theorem normalize_gauge (g h p : SU2) (q : Quaternion ℝ) :
    normalize ((g : Quaternion ℝ) * q * (h⁻¹ : SU2)) (g * p * h⁻¹) =
      g * normalize q p * h⁻¹ := by
  by_cases hq : q = 0
  · simp [hq]
  have he : ‖(g : Quaternion ℝ) * q * (h⁻¹ : SU2)‖ = ‖q‖ := by
    rw [norm_mul, norm_mul, norm_unit, norm_unit, one_mul, mul_one]
  have hz : (g : Quaternion ℝ) * q * (h⁻¹ : SU2) ≠ 0 :=
    norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hq)
  apply Subtype.ext
  change (normalize _ _ : Quaternion ℝ) =
    (g : Quaternion ℝ) * (normalize q p : Quaternion ℝ) * (h⁻¹ : SU2)
  rw [normalize_val _ hz, normalize_val _ hq, he, mul_smul_comm, smul_mul_assoc]

theorem normalize_star (q : Quaternion ℝ) (p : SU2) :
    normalize (star q) p⁻¹ = (normalize q p)⁻¹ := by
  by_cases hq : q = 0
  · simp [hq]
  apply Subtype.ext
  change (normalize _ _ : Quaternion ℝ) = star (normalize q p : Quaternion ℝ)
  rw [normalize_val _ (star_ne_zero.mpr hq), normalize_val _ hq, Quaternion.norm_star,
    Quaternion.star_smul]

/-- The raw block uses the central word if the weighted sum vanishes. -/
def raw (v : Words) : SU2 := normalize (total v) (v center)

theorem raw_singular {v : Words} (h : total v = 0) : raw v = v center := by
  rw [raw, h, normalize_zero]

theorem raw_constant (p : SU2) : raw (fun _ => p) = p := by
  have he : total (fun _ => p) = (p : Quaternion ℝ) := by
    rw [total, ← Finset.sum_smul, weight_sum, one_smul]
  have hp : (p : Quaternion ℝ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_unit]; exact one_ne_zero)
  apply Subtype.ext
  change (raw _ : Quaternion ℝ) = (p : Quaternion ℝ)
  rw [raw, he, normalize_val _ hp, norm_unit, inv_one, one_smul]

/-- Gauge transformations at the two anchors act by left and right multiplication. -/
theorem raw_gauge (g h : SU2) (v : Words) :
    raw (fun e => g * v e * h⁻¹) = g * raw v * h⁻¹ := by
  have he : total (fun e => g * v e * h⁻¹) =
      (g : Quaternion ℝ) * total v * (h⁻¹ : SU2) := by
    unfold total
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro e _
    rw [mul_smul_comm, smul_mul_assoc]
    rfl
  rw [raw, he, raw, normalize_gauge]

theorem raw_inverse (v : Words) :
    raw (fun e => (v e)⁻¹) = (raw v)⁻¹ := by
  have he : total (fun e => (v e)⁻¹) = star (total v) := by
    unfold total
    rw [star_sum]
    apply sum_congr rfl
    intro e _
    rw [Quaternion.star_smul]
    rfl
  rw [raw, he, raw, normalize_star]

/-- The singular set is closed. On it the fallback is continuous, and on
its complement normalization by the nonzero norm is continuous. -/
theorem measurable_raw : Measurable raw := by
  let S := {v : Words | total v = 0}
  have hs : MeasurableSet S := (isClosed_eq continuous_total continuous_const).measurableSet
  apply measurable_of_restrict_of_restrict_compl hs
  · have he : S.restrict raw = fun v : S => v.val center := by
      funext v
      exact raw_singular v.property
    rw [he]
    exact ((continuous_apply center).comp continuous_subtype_val).measurable
  · have hq : Continuous (fun v : ↥(Sᶜ) => total v.val) :=
      continuous_total.comp continuous_subtype_val
    have hn (v : ↥(Sᶜ)) : total v.val ≠ 0 := v.property
    apply Continuous.measurable
    have emb : Topology.IsEmbedding (fun p : SU2 => (p : Quaternion ℝ)) :=
      Topology.IsEmbedding.subtypeVal
    apply emb.continuous_iff.mpr
    have he : (fun p : SU2 => (p : Quaternion ℝ)) ∘ (Sᶜ.restrict raw) =
        fun v : ↥(Sᶜ) => ‖total v.val‖⁻¹ • total v.val := by
      funext v
      exact normalize_val _ (hn v)
    rw [he]
    exact (hq.norm.inv₀ fun v => norm_ne_zero_iff.mpr (hn v)).smul hq

/-- A weight-preserving permutation fixing the center preserves the block,
including the choice on the singular set. -/
theorem raw_reindex (v : Words) (σ : Equiv.Perm Offset)
    (hw : ∀ e, weight (σ e) = weight e) (hc : σ center = center) :
    raw (fun e => v (σ e)) = raw v := by
  have he : total (fun e => v (σ e)) = total v := by
    unfold total
    exact Fintype.sum_equiv σ _ _ fun e => by rw [hw]
  rw [raw, he, hc, raw]

/-- In each coordinate the permutation either swaps the two outer offsets
or leaves them fixed. This covers all coordinate sign changes. -/
theorem raw_sign_changes (v : Words) (a b c : Equiv.Perm (Fin 3))
    (ha : a 1 = 1) (hb : b 1 = 1) (hc : c 1 = 1) :
    raw (fun e => v (a e.1, b e.2.1, c e.2.2)) = raw v := by
  have ht (p : Equiv.Perm (Fin 3)) (hp : p 1 = 1) (i : Fin 3) : tent (p i) = tent i := by
    have h : p i = 1 ↔ i = 1 := by rw [← hp, Equiv.apply_eq_iff_eq, hp]
    simp only [tent, h]
  apply raw_reindex v (Equiv.prodCongr a (Equiv.prodCongr b c))
  · intro e
    change tent (a e.1) * (tent (b e.2.1) * tent (c e.2.2)) = _
    rw [ht a ha, ht b hb, ht c hc]
    rfl
  · change (a 1, b 1, c 1) = center
    rw [ha, hb, hc]
    rfl

/-- Each word starts at the lower anchor, follows a connector `T`, then two
successive links `U,V`, and returns to the upper anchor along `S` in reverse. -/
def step (T U V S : Words) : SU2 :=
  raw fun e => T e * U e * V e * (S e)⁻¹

/-- At offset zero the connectors are empty paths. -/
theorem step_singular (T U V S : Words)
    (hT : T center = 1) (hS : S center = 1)
    (h : total (fun e => T e * U e * V e * (S e)⁻¹) = 0) :
    step T U V S = U center * V center := by
  unfold step
  rw [raw_singular h, hT, hS]
  simp

/-- The internal gauge transformations cancel separately in every word. -/
theorem step_gauge (T U V S : Words) (g h : SU2) (a b c : Words) :
    step (fun e => g * T e * (a e)⁻¹) (fun e => a e * U e * (b e)⁻¹)
      (fun e => b e * V e * (c e)⁻¹) (fun e => h * S e * (c e)⁻¹) =
      g * step T U V S * h⁻¹ := by
  unfold step
  rw [← raw_gauge]
  congr 1
  funext e
  simp [mul_assoc]

/-- Reversal exchanges the anchors and traverses the two links backwards. -/
theorem step_inverse (T U V S : Words) :
    step S (fun e => (V e)⁻¹) (fun e => (U e)⁻¹) T = (step T U V S)⁻¹ := by
  unfold step
  rw [← raw_inverse]
  congr 1
  funext e
  simp [mul_assoc]

/-- Any measurable collection of oriented parallel transports gives a
measurable coarse link, without a nonvanishing assumption. -/
theorem measurable_step {X : Type*} [MeasurableSpace X] (T U V S : X → Words)
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V) (hS : Measurable S) :
    Measurable (fun x => step (T x) (U x) (V x) (S x)) := by
  apply measurable_raw.comp
  apply measurable_pi_iff.mpr
  intro e
  exact (((measurable_pi_iff.mp hT e).mul (measurable_pi_iff.mp hU e)).mul
    (measurable_pi_iff.mp hV e)).mul (measurable_pi_iff.mp hS e).inv

end KS.Block
