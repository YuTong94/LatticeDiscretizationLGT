import KSRefinement.FrozenGraph

/-!
# Quantitative implicit differentiation in maximum product norms

The bound is independent of the dimensions. The operator used for the
solve can be any bounded left inverse at the point. No estimates on
derivatives of the inverse family are needed.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Finset
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {A B C D : ℝ} {x : E}

variable {f : E → F} {P : E × F → G} {T : G →L[ℝ] F}

def implicitCost (A B C : ℝ) : ℕ → ℝ
  | 0 => B
  | n+1 =>
    let U := implicitCost A B C n
    let W := AtBound.compCost n A (max (max B 1) U)
    max B (C * (W + 2^n*(W+W)*max 1 U))

theorem Subexponential.implicitCost {a b c : ℕ → ℝ}
    (ha : Subexponential a) (hb : Subexponential b) (hc : Subexponential c) (n : ℕ) :
    Subexponential (fun i => Smooth.implicitCost (a i) (b i) (c i) n) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    have h₁ := Subexponential.const zero_le_one
    have hw := ha.compose ((hb.max h₁).max ih) n
    exact hb.max (hc.mul (hw.add (((Subexponential.const
      (by positivity : 0 ≤ (2:ℝ)^n)).mul (hw.add hw)).mul (h₁.max ih))))

theorem directional_input (hf : AtBound n f x A) {u : E} (hu : ‖u‖ ≤ 1) :
    ∀ j, j < n → ‖iteratedFDeriv ℝ j (fun y => (u,fixedDir f u y)) x‖ ≤ max 1 A := by
  intro j hj
  have h := (hf.lower (Nat.succ_le_of_lt hj)).fixedDir_le hu
  exact ((AtBound.const hu).prod h).estimate _ le_rfl

theorem implicit_direction (hP : AtBound (n+1) P (x,f x) A)
    (hs : ContDiffAt ℝ (↑(n+1:ℕ)) f x) (hf : AtBound n f x D)
    (he : ∀ᶠ y in 𝓝 x, P (y,f y) = 0)
    (ht : ∀ v, T (alongGraph P f x (0,v)) = v) (hc : ‖T‖ ≤ C)
    (hx : ‖x‖ ≤ B) {u : E} (hu : ‖u‖ ≤ 1) :
    let W := AtBound.compCost n A (max (max B 1) D)
    AtBound n (fixedDir f u) x (C * (W + 2^n*(W+W)*max 1 D)) := by
  let W := AtBound.compCost n A (max (max B 1) D)
  let L := alongGraph P f
  have hL : AtBound n L x W := by
    exact AtBound.comp (f := fun y => (y,f y)) (x := x) hP.derivative
      ((AtBound.identity hx n).prod hf)
  have hv : ‖(u,(0:F))‖ ≤ 1 :=
    norm_prod_le_iff.mpr ⟨hu,by simp⟩
  have h0 : ‖L x (u,0)‖ ≤ W :=
    ((L x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hL.value)
  have hd := (hL.sub (AtBound.const hL.value)).apply_vanishing (sub_self _)
    (contDiffAt_const.prodMk (smooth_fixedDir hs u)) (zero_le_one.trans (le_max_left ..))
    (directional_input hf hu)
  refine (((AtBound.const h0).add hd).linear T hc).neg.congr ?_
  exact frozen_derivative hP.smooth hs he ht u

theorem implicit_bound (hP : AtBound n P (x,f x) A)
    (hs : ContDiffAt ℝ n f x) (he : ∀ᶠ y in 𝓝 x, P (y,f y) = 0)
    (ht : ∀ v, T (alongGraph P f x (0,v)) = v) (hc : ‖T‖ ≤ C)
    (hx : ‖x‖ ≤ B) (hf : ‖f x‖ ≤ B) : AtBound n f x (implicitCost A B C n) := by
  induction n with
  | zero => exact AtBound.zero (by simpa using hs) hf
  | succ n ih =>
    have h := ih (hP.lower (Nat.le_succ n)) (hs.of_le (by simp))
    have hd {u : E} (hu : ‖u‖ ≤ 1) := implicit_direction hP hs h he ht hc hx hu
    rw [implicitCost]
    exact AtBound.succ hs hf (hd (u := 0) (by simp)).nonneg (fun _ hu => hd hu)

end KS.Smooth
