import KSRefinement.OscillatorForm

/-!
# Transverse and longitudinal decomposition of a spatial Fourier pair

The upper endpoint is pulled back by the temporal link. Its spatial
curl is the time phase times the initial curl. The zero spatial mode
has two longitudinal oscillators.
-/

noncomputable section
namespace KS.Slab
open Real
open scoped ComplexConjugate

def omega (d e : ℂ) := √(‖d‖^2 + ‖e‖^2)

def along (d e x y : ℂ) := (conj d * x + conj e * y) / (omega d e:ℂ)

def across (d e x y : ℂ) := (d * y - e * x) / (omega d e:ℂ)

theorem omega_sq (d e : ℂ) : omega d e ^ 2 = ‖d‖^2 + ‖e‖^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem decompose {d e : ℂ} (ho : 0 < omega d e) (x y : ℂ) :
    ‖along d e x y‖^2 + ‖across d e x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [along,across,norm_div,norm_div,Complex.norm_of_nonneg ho.le,div_pow,div_pow,
    ← add_div,div_eq_iff (pow_pos ho _).ne',omega_sq]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem transverse_scale {d e : ℂ} (ho : 0 < omega d e) (x y : ℂ) :
    omega d e ^ 2 * ‖across d e x y‖^2 = ‖d*y-e*x‖^2 := by
  rw [across,norm_div,Complex.norm_of_nonneg ho.le,div_pow,
    mul_div_cancel₀ _ (pow_pos ho _).ne']

def pairEnergy (c : ℝ) (d e x y X Y : ℂ) :=
  if omega d e = 0 then endpoint c 0 x X + endpoint c 0 y Y
  else endpoint c 0 (along d e x y) (along d e X Y) +
    endpoint c (omega d e) (across d e x y) (across d e X Y)

/-- p is the time phase. The gradient of the temporal component z is
subtracted from the two upper spatial links. -/
theorem pulled {c : ℝ} (hc : 0 < c) {p : ℂ} (hp : ‖p‖ = 1) (d e x y z : ℂ) :
    2 * pairEnergy c d e x y (p*x-d*z) (p*y-e*z) =
      1/c * (‖(p-1)*x - d*z‖^2 + ‖(p-1)*y - e*z‖^2) +
      magnetic c (‖d‖^2 + ‖e‖^2) (timeFactor p) * ‖d*y-e*x‖^2 := by
  let X := p*x-d*z
  let Y := p*y-e*z
  rw [show (p-1)*x - d*z = X-x by unfold X; ring,
    show (p-1)*y - e*z = Y-y by unfold Y; ring,pairEnergy]
  split
  · rename_i h
    have hh := omega_sq d e
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hh
    have hd := norm_eq_zero.mp (show ‖d‖ = 0 by nlinarith [sq_nonneg ‖e‖])
    have he := norm_eq_zero.mp (show ‖e‖ = 0 by nlinarith [sq_nonneg ‖d‖])
    rw [longitudinal,longitudinal,hd,he,zero_mul y,zero_mul x,sub_self,norm_zero]
    unfold X Y
    rw [hd,he]
    ring
  rename_i h
  have ho : 0 < omega d e := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm h)
  have ha : across d e X Y = p * across d e x y := by unfold X Y across; ring
  have hD := decompose ho (X-x) (Y-y)
  rw [show along d e (X-x) (Y-y) = along d e X Y - along d e x y by unfold along; ring,
    show across d e (X-x) (Y-y) = across d e X Y - across d e x y by unfold across; ring,ha] at hD
  change 2 * (endpoint c 0 (along d e x y) (along d e X Y) +
    endpoint c (omega d e) (across d e x y) (across d e X Y)) = _
  rw [mul_add,ha,transverse hc ho.le hp,transverse_scale ho,omega_sq,longitudinal,← hD]
  ring

end KS.Slab
