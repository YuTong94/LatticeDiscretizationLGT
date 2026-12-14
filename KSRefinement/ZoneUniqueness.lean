import KSRefinement.ZoneSeries

/-!
# Uniqueness of the Fourier coefficients on the momentum cube

The three applications of the one-dimensional theorem only require
continuity, periodicity and vanishing coefficients.
-/

noncomputable section
namespace KS.Brillouin
open Fiber Strip Real

def Periodic (f : Momentum → ℂ) := ∀ a b d,
  f (point (a+2*π) b d) = f (point a b d) ∧
  f (point a (b+2*π) d) = f (point a b d) ∧
  f (point a b (d+2*π)) = f (point a b d)

variable {f g : Momentum → ℂ} {F : Point → ℂ} {R : ℝ}

theorem periodic_of_regular (hf : Regular R F) : Periodic (fun θ => F (center θ)) := by
  intro a b d
  have he (x y z : ℝ) (k : Cover.Site)
      (h : x = a + 2*π*k 0) (h' : y = b + 2*π*k 1) (h'' : z = d + 2*π*k 2) :
      F (center (point x y z)) = F (center (point a b d)) := by
    rw [← hf.periodic (center (point a b d)) k]
    congr 1
    funext i
    fin_cases i <;> simp [center,period,point,h,h',h'']
  exact ⟨he _ _ _ (Cover.point 1 0 0) (by simp [Cover.point]) (by simp [Cover.point])
      (by simp [Cover.point]),
    he _ _ _ (Cover.point 0 1 0) (by simp [Cover.point]) (by simp [Cover.point]) (by simp [Cover.point]),
    he _ _ _ (Cover.point 0 0 1) (by simp [Cover.point]) (by simp [Cover.point]) (by simp [Cover.point])⟩

theorem Periodic.sub (hf : Periodic f) (hg : Periodic g) :
    Periodic (fun θ => f θ - g θ) := by
  intro a b d
  obtain ⟨h₁,h₂,h₃⟩ := hf a b d
  obtain ⟨k₁,k₂,k₃⟩ := hg a b d
  simp only [h₁,h₂,h₃,k₁,k₂,k₃,and_self]

theorem unique (hc : Continuous f) (hp : Periodic f)
    (h : ∀ n, avg (fun θ => character (center θ) n * f θ) = 0) (θ : Momentum) : f θ = 0 := by
  let G (k : ℤ) (a b : ℝ) := mean fun d => tone k d * f (point a b d)
  let H (k j : ℤ) (a : ℝ) := mean fun b => tone j b * G k a b
  have hh (k j l : ℤ) : mean (fun a => tone l a * H k j a) = 0 := by
    have ht (a b d : ℝ) : character (center (point a b d)) (Cover.point l j k) * f (point a b d) =
        tone l a * (tone j b * (tone k d * f (point a b d))) := by
      rw [char_point]
      simp only [mul_assoc]; rfl
    have hz := h (Cover.point l j k)
    simp only [avg,ht,mean_const_mul] at hz
    exact hz
  have ch (k j : ℤ) : Continuous (H k j) := by
    unfold H G
    apply mean_continuous
    unfold Function.uncurry
    apply Continuous.mul (by fun_prop)
    apply mean_continuous
    unfold Function.uncurry
    fun_prop
  have zh (k j : ℤ) (a : ℝ) : H k j a = 0 := by
    refine one_unique (ch k j) ?_ (hh k j) a
    intro s
    unfold H G
    simp only [(hp s _ _).1]
  have zg (k : ℤ) (a b : ℝ) : G k a b = 0 := by
    have cg : Continuous (G k a) := by
      unfold G
      apply mean_continuous
      unfold Function.uncurry
      fun_prop
    refine one_unique cg ?_ (fun j => zh k j a) b
    intro s
    unfold G
    simp only [(hp a s _).2.1]
  rw [← point_eta θ]
  exact one_unique (f := fun d => f (point (θ 0) (θ 1) d)) (by fun_prop)
    (fun d => (hp _ _ d).2.2) (fun k => zg k _ _) _

end KS.Brillouin
