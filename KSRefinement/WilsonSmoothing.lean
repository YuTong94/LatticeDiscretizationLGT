import KSRefinement.CurvatureSmoothing

/-!
# Positive-time spatial regularity in temporal gauge

A single initial bound on the plaquette chord at most one suffices.
The two smoothing windows can be placed anywhere after the starting
time. The constants do not depend on the time elapsed before them.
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

theorem curv_le_iff {U : Config N} : ‖curv U‖ ≤ K ↔ ∀ x, ‖square U x-1‖ ≤ K / (N:ℝ)^2 := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have he (x : Vertex N) : ‖curv U x‖ = (N:ℝ)^2 * ‖square U x-1‖ := by
    rw [curv_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  constructor
  · intro h y
    rw [le_div_iff₀ (by positivity),mul_comm,← he]
    exact (norm_le_pi_norm _ _).trans h
  intro h
  have hf (y : Vertex N) : ‖curv U y‖ ≤ K := by
    have hh := h y
    rwa [le_div_iff₀ (by positivity),mul_comm,← he] at hh
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hf 0))).mpr hf

theorem Evolves.preserve (h : Evolves V ((N:ℝ)^2) a)
    (hK : K ≤ (N:ℝ)^2) (h₀ : ‖curv (V a)‖ ≤ K) (ht : a ≤ t) :
    ‖curv (V t)‖ ≤ K := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  exact curv_le_iff.mpr (h.curvature (sq_nonneg _) ht
    ((div_le_one (by positivity)).mpr hK) (curv_le_iff.mp h₀))

theorem Evolves.gradient (h : Evolves V ((N:ℝ)^2) a)
    (hK : K ≤ (N:ℝ)^2) (h₀ : ‖curv (V a)‖ ≤ K)
    (hs : short (46*K) r) (ht : a+r ≤ t) :
    First (V t) (curv (V t)) K (firstCost K r) := by
  have hk := (norm_nonneg _).trans h₀
  have he : a ≤ t-r := by linarith
  have hw : short (38*K) (t-(t-r)) := by
    rw [sub_sub_cancel]
    exact hs.mono (by positivity) (by linarith)
  have hh := (h.after he).first hk hw (fun _ hu => h.preserve hK h₀ (he.trans hu.1))
  rwa [sub_sub_cancel] at hh

theorem Evolves.smooth (h : Evolves V ((N:ℝ)^2) a)
    (hK : K ≤ (N:ℝ)^2) (h₀ : ‖curv (V a)‖ ≤ K)
    (hs : short (46*K) r) (ht : a+2*r ≤ t) :
    Second (V t) (curv (V t)) K (firstCost K r) (secondCost K (firstCost K r) r) := by
  have hk := (norm_nonneg _).trans h₀
  have ha : a+r ≤ t-r := by linarith
  have he := (le_add_of_nonneg_right hs.1.le).trans ha
  have hw : short (46*K) (t-(t-r)) := by rwa [sub_sub_cancel]
  have hh := (h.after he).second hk (firstCost_nn hk hs.1.le) hw
    (fun _ hu => h.gradient hK h₀ hs (ha.trans hu.1))
  rwa [sub_sub_cancel] at hh

end KS.WilsonHeat
