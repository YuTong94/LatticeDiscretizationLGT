import KSRefinement.OscillatorSeries

/-!
# The exact mode form of the quadratic KS slab

The endpoint energy is written with the factor 1/2 of the action.
On a spatial transverse mode, the pullback of the terminal endpoint
acts by a unit complex phase. A longitudinal mode has frequency zero.
-/

noncomputable section
namespace KS.Slab
open Real
open scoped ComplexConjugate

def timeFactor (p : ℂ) := 1 - p.re

theorem time_bounds {p : ℂ} (hp : ‖p‖ = 1) : 0 ≤ timeFactor p ∧ timeFactor p ≤ 2 := by
  have h := Complex.abs_re_le_norm p
  rw [hp,abs_le] at h
  unfold timeFactor
  constructor <;> linarith

theorem time_norm {p : ℂ} (hp : ‖p‖ = 1) : ‖p-1‖^2 = 2 * timeFactor p := by
  have h : p.re * p.re + p.im * p.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hp,one_pow]
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,timeFactor]
  linarith only [h]

theorem ratio_identity {c ω : ℝ} (hc : 0 < c) (hw : 0 < ω) (u : ℝ) :
    2 * ω * (cosh (c*ω) - 1 + u) / sinh (c*ω) =
      2*u/c + magnetic c (ω^2) u * ω^2 := by
  let x := (c*ω)^2
  have hx : 0 ≤ x := sq_nonneg _
  have hs := zero_lt_one.trans_le (series_one hx)
  have hr : series 1 x = 1 + x * series 3 x := by
    rw [series_rec hx]
    norm_num
  rw [cosh_expand,sinh_expand,magnetic,← mul_pow]
  change 2*ω*(1+x*series 2 x-1+u)/(c*ω*series 1 x) =
    2*u/c + (2*c*(series 2 x-u*series 3 x)/series 1 x)*ω^2
  field_simp
  rw [hr]
  unfold x
  ring

def endpoint (c ω : ℝ) (x y : ℂ) :=
  if ω = 0 then ‖y-x‖^2 / (2*c) else
    ω / (2 * sinh (c*ω)) *
      ((‖x‖^2 + ‖y‖^2) * cosh (c*ω) - 2 * (conj x * y).re)

@[simp] theorem longitudinal (c : ℝ) (x y : ℂ) : endpoint c 0 x y = ‖y-x‖^2 / (2*c) := by
  simp [endpoint]

theorem transverse {c ω : ℝ} (hc : 0 < c) (hw : 0 ≤ ω) {p : ℂ} (hp : ‖p‖ = 1) (x : ℂ) :
    2 * endpoint c ω x (p*x) =
      1/c * ‖p*x-x‖^2 + magnetic c (ω^2) (timeFactor p) * (ω^2 * ‖x‖^2) := by
  rcases hw.eq_or_lt with hz|h
  · rw [← hz,longitudinal]
    ring
  have he : (conj x * (p*x)).re = p.re * ‖x‖^2 := by
    rw [mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hn : ‖p*x-x‖^2 = 2*timeFactor p * ‖x‖^2 := by
    rw [show p*x-x = (p-1)*x by ring,norm_mul,mul_pow,time_norm hp]
  have hh := congrArg (fun z => z * ‖x‖^2) (ratio_identity hc h (timeFactor p))
  rw [endpoint,if_neg h.ne',he,hn,norm_mul,hp,one_mul]
  unfold timeFactor at *
  dsimp only at hh
  linear_combination hh

end KS.Slab
