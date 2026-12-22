import KSRefinement.ZoneUniqueness

/-!
# Absolute Fourier inversion and coefficient extraction on the cover

The sign is chosen so that an input at x contributes the coefficient
with index -x. The reconstructed wave then has positive frequency x.
-/

noncomputable section
namespace KS.Brillouin
open Fiber Strip Real
open Cover (Site)

def Transforms (w : Site → ℂ) (g : Momentum → ℂ) :=
  ∀ θ, HasSum (fun x => w x * character (center θ) x) (g θ)

def synth (w : Site → ℂ) (θ : Momentum) := ∑' x, w x * character (center θ) x

variable {w : Site → ℂ} {f g : Momentum → ℂ} {F : Point → ℂ} {R : ℝ}

theorem synth_sum (hw : Summable w) : Transforms w (synth w) := by
  intro θ
  apply Summable.hasSum
  exact Summable.of_norm_bounded hw.norm (fun x => by rw [norm_mul,character_norm,mul_one])

theorem synth_periodic (w : Site → ℂ) : Periodic (synth w) := by
  intro a b d
  have h (x : Site) := periodic_of_regular (character_regular zero_lt_one x) a b d
  exact ⟨tsum_congr (fun x => congrArg (w x * ·) (h x).1),
    tsum_congr (fun x => congrArg (w x * ·) (h x).2.1),
    tsum_congr (fun x => congrArg (w x * ·) (h x).2.2)⟩

theorem synth_continuous (hw : Summable w) : Continuous (synth w) :=
  continuous_tsum (fun x => continuous_const.mul (char_continuous x)) hw.norm
    (fun x θ => by rw [norm_mul,character_norm,mul_one])

theorem extract (hw : Summable w) (hg : Transforms w g) (n : Site) :
    avg (fun θ => character (center θ) n * g θ) = w (-n) := by
  let term := fun (x : Site) (θ : Momentum) => w x * character (center θ) (n+x)
  have hs (θ : Momentum) : HasSum (fun x => term x θ) (character (center θ) n * g θ) := by
    exact ((hg θ).mul_left _).congr_fun (fun x => by unfold term; rw [character_add]; ring)
  have ha := avg_hasSum (f := term) hw.norm
    (fun x => continuous_const.mul (char_continuous _))
    (fun _ _ => by simp [term]) hs
  have he (x : Site) : avg (term x) = if x = -n then w x else 0 := by
    have hh : n+x = 0 ↔ x = -n := by rw [add_comm]; exact eq_neg_iff_add_eq_zero.symm
    simp [term,avg_const_mul,avg_char,hh]
  rw [← ha.tsum_eq]
  simp only [he]
  rw [tsum_eq_single (-n) (by intro x hx; simp [hx]),ite_eq_left rfl]

theorem invert (hw : Summable w) (hc : Continuous f) (hp : Periodic f)
    (he : ∀ n, avg (fun θ => character (center θ) n * f θ) = w (-n)) : Transforms w f := by
  have hh (n : Site) : avg (fun θ => character (center θ) n * (synth w θ - f θ)) = 0 := by
    simp only [mul_sub]
    rw [avg_sub ((char_continuous n).fun_mul (synth_continuous hw)) ((char_continuous n).fun_mul hc),
      extract hw (synth_sum hw),he,sub_self]
  intro θ
  have ht := sub_eq_zero.mp (unique ((synth_continuous hw).sub hc)
    ((synth_periodic w).sub hp) hh θ)
  rw [← ht]
  exact synth_sum hw θ

theorem inversion (hf : Regular R F) (hw : Summable w) (he : ∀ n, w n = coeff F (-n)) :
    Transforms w (fun θ => F (center θ)) := by
  apply invert hw hf.continuous (periodic_of_regular hf)
  intro n
  rw [he,neg_neg]
  rfl

end KS.Brillouin
