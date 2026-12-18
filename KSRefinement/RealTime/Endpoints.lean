import KSRefinement.RealTime.System

/-!
# Simultaneous removal of two boundary regulators

The middle of the product can contain arbitrary real gaps. Its only
analytic role here is as a fixed contraction.
-/
noncomputable section
namespace KS.RealTime
open Real ComplexConjugate
open scoped InnerProductSpace

variable {α : Type} {D u T B δ ε : ℝ} {S P : System α}

namespace System

theorem two_bound {x y : S.H} (w : Word α) (hx : S.L.Ready D x) (hy : S.L.Ready D y)
    {z v : ℂ} (hz : z ∈ strip D) (hv : v ∈ strip D) :
    ‖S.two w x y z v‖ ≤ 4 := by
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hx.at_point (show conj z ∈ strip D from hz)).2
    ((S.core_le _ _).trans (hy.at_point hv).2) (norm_nonneg _) (by norm_num)).trans ?_)
  norm_num

theorem two_right {y : S.H} (w : Word α) (x : S.H) (hy : S.L.Ready D y) (z : ℂ) :
    DifferentiableOn ℂ (S.two w x y z) (strip D) := by
  refine (hy.right (ContinuousLinearMap.adjoint (S.core w) (S.L.move (conj z) x))).congr ?_
  intro v _
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- A bound on the norm of a Euclidean displacement. -/
def Displacement (S : System α) (u ε : ℝ) (x : S.H) : Prop :=
  S.L.Acts u x (S.L.move u x) ∧ ‖x - S.L.move u x‖ ≤ ε ∧ ‖S.L.move u x‖ ≤ 1

theorem two_remove (w : Word α) {x y : S.H} (t s : ℝ) (h : ‖x‖ ≤ 1)
    (hx : S.Displacement u ε x) (hy : S.Displacement u ε y) :
    ‖S.two w x y (imaginary t) (imaginary s) -
      S.two w x y (u + imaginary t) (u + imaginary s)‖ ≤ 2*ε := by
  simp only [two,map_add,Complex.conj_ofReal,conj_imaginary,hx.1.shift,hy.1.shift]
  let x₀ := S.L.U (-t) x
  let x₁ := S.L.U (-t) (S.L.move u x)
  let y₀ := S.L.U s y
  let y₁ := S.L.U s (S.L.move u y)
  change ‖⟪x₀,S.core w y₀⟫_ℂ - ⟪x₁,S.core w y₁⟫_ℂ‖ ≤ _
  have ex : ‖x₀-x₁‖ ≤ ε := by
    unfold x₀ x₁
    rw [← map_sub]
    exact (S.L.U_le _ _).trans hx.2.1
  have ey : ‖y₀-y₁‖ ≤ ε := by
    unfold y₀ y₁
    rw [← map_sub]
    exact (S.L.U_le _ _).trans hy.2.1
  rw [← sub_add_sub_cancel _ ⟪x₀,S.core w y₁⟫_ℂ,← inner_sub_right,← inner_sub_left,
    ← map_sub,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((S.L.U_le _ _).trans h)).trans ((S.core_le _ _).trans ey)))
    ((norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((S.core_le _ _).trans ((S.L.U_le _ _).trans hy.2.2))).trans ex)))

end System

structure Window (D T δ u B : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ D
  horizon : 0 ≤ T
  cost : 1 ≤ B
  step : 0 < δ
  fine : 16*δ ≤ u*exp (-B)
  gain_le : gain D T*u ≤ 1
  large : 2 ≤ gain D T*u*B

def loss (D T u B : ℝ) := 8*exp (-(gain D T*u*(gain D T*u*B/2)))

theorem continue_pair (w : Word α) {x y : S.H} {a b : P.H}
    (hx : S.L.Ready D x) (hy : S.L.Ready D y) (ha : P.L.Ready D a) (hb : P.L.Ready D b)
    (dx : S.Displacement u ε x) (dy : S.Displacement u ε y)
    (da : P.Displacement u ε a) (db : P.Displacement u ε b)
    (h : Window D T δ u B) {t s : ℝ} (ht : |t| ≤ T) (hs : |s| ≤ T)
    (small : ∀ j : ℕ, j*δ < 2*D → ∀ k : ℕ, k*δ < 2*D →
      ‖S.two w x y (j*δ:ℝ) (k*δ:ℝ) - P.two w a b (j*δ:ℝ) (k*δ:ℝ)‖ ≤
        8 * exp (-(2*B))) :
    ‖S.two w x y (imaginary t) (imaginary s) - P.two w a b (imaginary t) (imaginary s)‖ ≤
      4*ε + loss D T u B := by
  let f := fun z v => S.two w x y z v - P.two w a b z v
  have bound (z v : ℂ) (hz : z ∈ strip D) (hv : v ∈ strip D) : ‖f z v‖ ≤ 8 :=
    (norm_sub_le _ _).trans ((add_le_add (S.two_bound w hx hy hz hv)
      (P.two_bound w ha hb hz hv)).trans_eq (by norm_num))
  have h₁ (v : ℂ) (hv : v ∈ strip D) : Regular D (fun z => f z v) :=
    ⟨(hx.left _).sub (ha.left _),fun z hz => bound z v hz hv⟩
  have h₂ (z : ℂ) (hz : z ∈ strip D) : Regular D (f z) :=
    ⟨(S.two_right w x hy z).sub (P.two_right w a hb z),fun v hv => bound z v hz hv⟩
  have H : ‖f (u + imaginary t) (u + imaginary s)‖ ≤ loss D T u B := by
    refine grid_pair h₁ h₂ h.pos h.small h.horizon h.cost h.step h.fine h.gain_le h.large
      ?_ (by simp) (by simpa) (by simp) (by simpa)
    rintro _ ⟨j,rfl⟩ _ hj _ ⟨k,rfl⟩ _ hk
    exact small j hj k hk
  have e₁ := S.two_remove w t s hx.unit dx dy
  have e₂ := P.two_remove w t s ha.unit da db
  rw [norm_sub_rev] at e₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S.two w x y (u + imaginary t)
    (u + imaginary s)) _).trans ?_
  refine (add_le_add e₁ ((norm_sub_le_norm_sub_add_norm_sub _ (P.two w a b
    (u + imaginary t) (u + imaginary s)) _).trans (add_le_add H e₂))).trans ?_
  linarith

end KS.RealTime
