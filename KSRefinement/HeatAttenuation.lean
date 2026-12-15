import KSRefinement.HeatProducts

/-!
# Combining the two-time estimate with contraction

For short outer times the two one-field estimates give the
unattenuated bound. For long outer times use the mixed estimate.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Wilson
variable {N : ℕ} [NeZero N]
variable {F : Ω → Field N} {l : List (Vertex N)} {u α p s : ℝ} {d : ℕ}
variable {U V v w : ℝ} {i j : Bool}
variable {G : Ω → SpatialHeat.Field N} {a₁ a₂ : List (Vertex N)}

theorem product_weights (hU : 0 < U) (hu : U ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A B : ℝ} {n : ℕ} (hn : d+n = 1)
    (hd : c ≤ a*b) (hf : U^((51/100:ℝ)+d)*a ≤ A)
    (hg : U^((51/100:ℝ)+n)*b ≤ B) :
    U^(103/50:ℝ)*c ≤ 2*(A*B) := by
  have h' : (d:ℝ)+n = 1 := by exact_mod_cast hn
  have he : U^(103/50:ℝ) =
      U^(1/25:ℝ) * U^((51/100:ℝ)+d) * U^((51/100:ℝ)+n) := by
    rw [← Real.rpow_add hU,← Real.rpow_add hU]
    congr 1
    linarith
  have hh : U^(1/25:ℝ) ≤ 2 := (Real.rpow_le_rpow hU.le hu (by norm_num : (0:ℝ) ≤ 1/25)).trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hA := le_trans (by positivity : 0 ≤ U^((51/100:ℝ)+d)*a) hf
  rw [he]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul hh (mul_le_mul hf hg (by positivity) hA)
    (by positivity) (by norm_num))
  apply le_of_eq
  ring

theorem combine_weights (hU : 0 < U) (hV : 0 < V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : U^(103/50:ℝ) * c ≤ a)
    (hd : V^(2/5:ℝ) * (U^(83/50:ℝ)*c) ≤ b) :
    U^(103/50:ℝ)*c ≤ (a+b)*attenuation U V := by
  have hV' := Real.rpow_pos_of_pos hV (2/5)
  unfold attenuation
  rw [mul_min_of_nonneg _ _ (add_nonneg ha hb),mul_one,le_min_iff]
  refine ⟨hc.trans (le_add_of_nonneg_right hb),?_⟩
  rw [← mul_div_assoc,le_div_iff₀ hV',
    show (103/50:ℝ) = 83/50 + 2/5 by norm_num,Real.rpow_add hU]
  exact le_trans (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_right (hd.trans (le_add_of_nonneg_left ha))
      (Real.rpow_nonneg hU.le (2/5)))

variable [TopologicalSpace Ω]

theorem DoubleData.bracket (h : DoubleData μ k (mixedJet a₁ a₂ F G) b)
    (h₁ : Steps a₁) (h₂ : Steps a₂) (hn : a₁.length + a₂.length = 1)
    {A B : ℝ} {x : Ω} (hF : Control (F x) (51/100) A) (hG : Control (G x) (51/100) A)
    (hB : 0 ≤ B) (he : doubleMax (mixedJet a₁ a₂ F G) x ≤ B)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    length N u^(103/50:ℝ) * ‖heat N v (mixed a₁ a₂ F G u x)‖ ≤
      (2*(A*A)+B)*attenuation (length N u) (length N v) := by
  refine combine_weights (length_pos N hu.1) (length_pos N hv.1)
    (mul_nonneg zero_le_two (mul_self_nonneg A)) hB ?_ ((h.dominates hu hv x).trans he)
  refine product_weights (length_pos N hu.1) (length_le_two N hu.1 hu.2)
    (norm_nonneg _) (norm_nonneg _) hn ?_
    (hF a₁ h₁ (by omega) u hu) (hG a₂ h₂ (by omega) u hu)
  refine ((heat N v).le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (heat_contract N hv.1)).trans (norm_mul_le ..)

end KS.Maximal
