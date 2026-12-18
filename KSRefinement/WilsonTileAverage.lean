import KSRefinement.WilsonWalkExpansion

/-!
# Covariant displacement of a transported rectangular average
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {u : ℝ}
open SpatialHeat
variable {D₀ D₁ : ℝ}
open FlowTransfer
variable {M m n l : ℕ} [NeZero M] {z : Vertex M}
variable {p q d : ℕ}

omit [NeZero N] in
theorem travel_sum {I : Type} (U : Config N) (i : Fin 2) (p : ℕ) (s : Finset I)
    (f : I → Section N) :
    travel U i p (∑ k ∈ s, f k) = ∑ k ∈ s, travel U i p (f k) := by
  funext y
  simp only [travel,walk,carry,Finset.sum_apply,mul_sum,sum_mul]

omit [NeZero N] in
theorem sweep_field (U : Config N) (i : Fin 2) (n : ℕ) (X : Section N) :
    sweepField U i n X = ∑ p ∈ range n, travel U i p X := by
  funext y
  simp only [sweepField,sweep,Finset.sum_apply,travel]

def patch (U : Config N) (X : Section N) (p q : ℕ) :=
  travel U 0 p (travel U 1 q X)

def average (U : Config N) (m : ℕ) (X : Section N) :=
  (m:ℝ)⁻¹^2 • ∑ p ∈ range m, ∑ q ∈ range m, patch U X p q

omit [NeZero N] in
theorem average_apply (U : Config N) (m : ℕ) (X : Section N) (x : Vertex N) :
    average U m X x = (m:ℝ)⁻¹^2 • tileSum U m x X := by
  rw [tileSum,sweep_field]
  have he := congrFun (sweep_field U 0 m (sweepField U 1 m X)) x
  rw [sweep_field U 1 m X] at he
  simp only [travel_sum] at he
  exact congrArg ((m:ℝ)⁻¹^2 • ·) he.symm

theorem average_le {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
    (f : ℕ → ℕ → I) (hm : m ≠ 0) (h : ∀ p < m, ∀ q < m, ‖f p q‖ ≤ A) :
    ‖(m:ℝ)⁻¹^2 • ∑ p ∈ range m, ∑ q ∈ range m, f p q‖ ≤ A := by
  have hp : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
    (g := fun _ => (m:ℝ)*A) ?_) (sq_nonneg _)) ?_
  · intro p hp
    refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => A)
      fun q hq => h p (mem_range.mp hp) q (mem_range.mp hq)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [sum_const,card_range,nsmul_eq_mul,inv_pow,← mul_assoc (m:ℝ),← sq,inv_mul_cancel_left₀
    (pow_ne_zero _ hp)]

theorem patch_move (h : Second U X K L J) (hp : p < m) (hq : q < m) (i : Fin 2) :
    ‖travel U i m (patch U X p q) - patch U X p q - linearStep U i m X‖ ≤
      9*((m*mesh N)^2*J) := by
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp.le) (mesh_pos N).le
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq.le) (mesh_pos N).le
  have ht := expand_triple h (le_refl (m*mesh N)) h₁ h₂ i 0 1
  have hw := expand_pair h h₁ h₂ 0 1
  refine le_trans ?_ ((add_le_add ht hw).trans_eq (by ring))
  refine le_trans ?_ (norm_sub_le ..)
  unfold patch
  exact le_of_eq (congrArg norm (by abel))


omit [NeZero N] in
theorem average_delta (U : Config N) (i : Fin 2) (hm : m ≠ 0) (X Z : Section N) :
    travel U i m (average U m X) - average U m X - Z =
      (m:ℝ)⁻¹^2 • ∑ p ∈ range m, ∑ q ∈ range m,
        (travel U i m (patch U X p q) - patch U X p q - Z) := by
  have hp : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [average,travel_smul,travel_sum,sum_sub_distrib,smul_sub,sum_const,card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul,
    inv_pow,mul_assoc,← sq,inv_mul_cancel₀ (pow_ne_zero _ hp),one_smul]

theorem average_move (h : Second U X K L J) (hm : m ≠ 0) (i : Fin 2) :
    ‖travel U i m (average U m X) - average U m X - linearStep U i m X‖ ≤
      9*((m*mesh N)^2*J) := by
  rw [average_delta U i hm]
  exact average_le _ hm fun _ hp _ hq => patch_move h hp hq i

end KS.WilsonHeat
