import KSRefinement.WilsonLinkBounds
import KSRefinement.SpatialRefinement

/-!
# Time normalization for the Wilson trajectories used in the trace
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
variable {n : ℕ} (M : Model N)

theorem rescale {a L : ℝ} {Φ : Flow N} (h : Solves a Φ)
    (ha : L/a = (N:ℝ)) (U : Config N) :
    Evolves (fun t => Φ (L^2*t) U) ((N:ℝ)^2) 0 := by
  intro t ht y k
  have hm : MapsTo (fun t => L^2*t) (Ici 0) (Ici 0) :=
    fun u hu => mul_nonneg (sq_nonneg L) (show 0 ≤ u from hu)
  have hd : HasDerivWithinAt (fun t => L^2*t) (L^2) (Ici 0) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (L^2)).hasDerivWithinAt (s := Ici 0)
  have he := (motion_of_solves h U (hm ht) y k).scomp t hd hm
  rw [smul_smul,← div_eq_mul_inv,← div_pow,ha] at he
  exact he

theorem flow_solves (n : ℕ) : Solves (M.a₀/2^n) (M.flow n) :=
  (Energy.exists_continuous_flow _ (div_pos M.spacing_pos (by positivity))).choose_spec.1

def physical (n : ℕ) (U : Config (N*2^n)) (t : ℝ) := M.flow n (M.L^2*t) U

theorem physical_motion (U : Config (N*2^n)) :
    Evolves (physical M n U) (((N*2^n:ℕ):ℝ)^2) 0 := by
  refine rescale (flow_solves M n) ?_ U
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_div_eq_mul_div, mul_div_right_comm,M.grid]

theorem physical_zero (U : Config (N*2^n)) : physical M n U 0 = U := by
  rw [physical,mul_zero,(flow_solves M n).initial]

theorem physical_gauge (U : Config (N*2^n)) (g : Gauge (N*2^n)) (ht : 0 ≤ t) :
    physical M n (gauge g U) t = gauge g (physical M n U t) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [physical_zero,physical_zero]
  exact (flow_solves M n).equivariant _ (mul_pos (pow_pos M.length_pos _) ht) g U

omit [NeZero N] in
theorem curv_gauge (U : Config N) (g : Gauge N) :
    curv (gauge g U) x = carry (g x) (curv U x) := by
  rw [curv_apply,curv_apply,square_holonomy,square_holonomy,holonomy_gauge,carry_smul,carry_sub]
  have he : carry (g x) 1 = 1 := by
    rw [carry,mul_one,unitary.mul_star_self_of_mem (g x).property]
  rw [he]
  rfl

theorem curv_norm_gauge (U : Config N) (g : Gauge N) :
    ‖curv (gauge g U)‖ = ‖curv U‖ := by
  have he (x : Vertex N) : ‖curv (gauge g U) x‖ = ‖curv U x‖ := by
    rw [curv_gauge,carry_norm]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x =>
      (he x).le.trans (norm_le_pi_norm _ _)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x =>
    (he x).ge.trans (norm_le_pi_norm _ _)

end KS.WilsonHeat
