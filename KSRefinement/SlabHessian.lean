import KSRefinement.CurlHessian
import KSRefinement.SaddleRegularity
import KSRefinement.OscillatorForm

/-!
# The slab symbol, its uniform inverse and its constrained lift

The time direction is zero. The two temporal faces carry the electric
coefficient 1/c. The remaining face carries the exact oscillator
correction in Slab.magnetic. The eigenvalue lies in [0,8].
-/

noncomputable section
namespace KS.Slab
open Real Finset Fiber Tent
open scoped InnerProductSpace

variable {N : ℕ} {c : ℝ} {θ : Momentum}

def phaseAt (θ : Momentum) (m : Alias N) (i : Dir) := phase (shifted θ m i / N)

def spatial (θ : Momentum) (m : Alias N) : ℝ :=
  ‖phaseAt θ m 1 - 1‖^2 + ‖phaseAt θ m 2 - 1‖^2

def temporal (θ : Momentum) (m : Alias N) := timeFactor (phaseAt θ m 0)

def faceWeight (c : ℝ) (θ : Momentum) (e : FaceIndex N) : ℝ :=
  if e.2.1 = 0 ∨ e.2.2 = 0 then 1/c else magnetic c (spatial θ e.1) (temporal θ e.1)

def hessian (N : ℕ) (c : ℝ) (θ : Momentum) : Links N →L[ℂ] Links N :=
  weighted θ (faceWeight c θ)

@[simp] theorem phaseAt_norm (θ : Momentum) (m : Alias N) (i : Dir) :
    ‖phaseAt θ m i‖ = 1 := phase_norm _

theorem spatial_bounds (θ : Momentum) (m : Alias N) : 0 ≤ spatial θ m ∧ spatial θ m ≤ 8 := by
  have hh (i : Dir) : ‖phaseAt θ m i - 1‖^2 ≤ 4 := by
    have ht := norm_sub_le (phaseAt θ m i) (1:ℂ)
    rw [phaseAt_norm,norm_one] at ht
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by norm_num)
  exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),(add_le_add (hh 1) (hh 2)).trans_eq (by norm_num)⟩

theorem face_bounds (hc : 0 < c) (θ : Momentum) (e : FaceIndex N) :
    lower c ≤ faceWeight c θ e ∧ faceWeight c θ e ≤ upper c := by
  unfold faceWeight
  split
  · exact ⟨min_le_of_right_le (min_le_left _ _),le_max_of_le_right (le_max_left _ _)⟩
  have hs := spatial_bounds θ e.1
  have ht := time_bounds (phaseAt_norm θ e.1 0)
  exact magnetic_bounds hc hs.1 hs.2 ht.1 ht.2

theorem quadratic (N : ℕ) (hc : 0 < c) (θ : Momentum) :
    Quadratic θ (lower c) (upper c) (hessian N c θ) :=
  weighted_quadratic θ _ (lower_pos hc) (min_le_left _ _) (le_max_left _ _) (face_bounds hc θ)

theorem diagonal (N : ℕ) (c : ℝ) (θ : Momentum) : Diagonal (hessian N c θ) :=
  fromFaces_diagonal _ _ _

/-- Uniform in every mesh and every real frequency, including θ = 0. -/
theorem G2 (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (p : Pair N) :
    ∃! u : Pair N, saddle θ (hessian N c θ) u = p ∧
      H2 θ u.1 + ‖u.2‖ ≤ regularity (lower c) (upper c) * (‖p.1‖ + ‖p.2‖) :=
  (quadratic N hc θ).G2 hN hθ (diagonal _ _ _) p

def lift (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) :=
  (quadratic N hc θ).lift hN hθ

def multiplier (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) :=
  (quadratic N hc θ).multiplier hN hθ

theorem constraints (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (B : Vector) :
    hessian N c θ (lift hc hN hθ B) + Lstar N θ (multiplier hc hN hθ B) = 0 ∧
    L N θ (lift hc hN hθ B) = B ∧
    P N θ (divergence N θ (lift hc hN hθ B)) = 0 :=
  (quadratic N hc θ).constraints hN hθ B

theorem lift_bound (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (B : Vector) :
    H2 θ (lift hc hN hθ B) + ‖multiplier hc hN hθ B‖ ≤
      regularity (lower c) (upper c) * ‖B‖ := by
  obtain ⟨u,⟨he,hu⟩,_⟩ := G2 hc hN hθ (0,B)
  rw [← (quadratic N hc θ).unique hN hθ u,he] at hu
  simp only [norm_zero,zero_add] at hu
  exact hu

end KS.Slab
