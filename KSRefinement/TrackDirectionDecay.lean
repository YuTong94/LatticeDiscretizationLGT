import KSRefinement.TrackPerturb

/-!
# Locality of directional derivatives from scalar interpolation

Both the base points and the velocities may have small errors.
The interpolation parameter is one real variable, even for
comparisons between lattices of different sizes.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}
variable {v : Data N} {u : Data M}

def DirectionDecay (F : SiteFn) (r η C : ℝ) :=
  ∀ ⦃N M⦄ [NeZero N] [NeZero M] ⦃x : Vertex N⦄ ⦃y : Vertex M⦄
    ⦃p v : Data N⦄ ⦃q u : Data M⦄ ⦃R : ℝ⦄, Zone r p → Zone r q → 0 ≤ R →
    Fits N M R → NearData x y R (exp (-pathRate * R)) p q →
    NearData x y R (exp (-pathRate * R)) v u → ‖v‖ ≤ 2 → ‖u‖ ≤ 2 →
    |fderiv ℝ (F N x) p v - fderiv ℝ (F M y) q u| ≤ C * exp (-η * R)

def varyCost (n : ℕ) (C : ℝ) := AtBound.compCost n C (2 + 2^n * 1 * 2)

theorem UniformOn.vary_bound (h : UniformOn F s n C) (hp : Zone r p)
    (hv : ‖v‖ ≤ 2) (ht : ‖t‖ < 1) (hz : Zone s (vary p v t)) (x : Vertex N) :
    AtBound n (fun t => F N x (vary p v t)) t (varyCost n C) :=
  (h hz x).comp (f := vary p v) (vary_jet hp hv ht n)

theorem Local.direction (h : Local F) (hr : Room r) :
    ∃ η C, 0 < η ∧ 1 ≤ C ∧ DirectionDecay F r η C := by
  obtain ⟨s,hrs,hs⟩ := hr.larger
  obtain ⟨δ,hδ,hδ₁,hp'⟩ := perturb_radius hr hs hrs
  obtain ⟨η,B,hη,hb,ha⟩ := h.approximate hs
  let β := min η pathRate
  have hβ : 0 < β := lt_min hη pathRate_pos
  obtain ⟨n,hn⟩ := first_rate (half_pos hβ) (half_lt_self hβ)
  obtain ⟨K,hk,hh⟩ := hn (half_lt_self hδ)
  obtain ⟨A,hA,hj⟩ := h.jets hs (n+1)
  let C := max (varyCost (n+1) A + varyCost (n+1) A) (3*B)
  have hc : 1 ≤ C := le_trans (by linarith only [hb] : 1 ≤ 3*B) (le_max_right ..)
  refine ⟨β/2,K*C,half_pos hβ,one_le_mul_of_one_le_of_one_le hk hc,?_⟩
  intro N M _ _ x y p v q u R hp hq hR hf he hd hv hu
  have ht := hh ℝ (zero_le_one.trans hc) hR
    (fun t => F N x (vary p v t) - F M y (vary q u t))
  have hjp := hj (hp.enlarge hs hrs.le) x
  have hjq := hj (hq.enlarge hs hrs.le) y
  rw [← Real.norm_eq_abs,← delta_deriv (hjp.smooth.differentiableAt (by simp))
    (hjq.smooth.differentiableAt (by simp))]
  refine ht (fun t h₀ => ?_) (fun t h₀ => ?_) 0 (by rw [norm_zero]; exact half_pos hδ)
    1 (by simp)
  · have h₁ := h₀.trans_le hδ₁
    exact ((hj.vary_bound hp hv h₁ (hp' _ _ _ _ hp hv h₀) x).sub
      (hj.vary_bound hq hu h₁ (hp' _ _ _ _ hq hu h₀) y)).mono (le_max_left ..)
  rw [Real.norm_eq_abs]
  have hl : |t| ≤ 1 := h₀.le.trans hδ₁
  have hle := ha (hp' _ _ _ _ hp hv h₀) (hp' _ _ _ _ hq hu h₀) hR hf
    (by positivity) (he.vary hd hl)
  refine hle.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..)
    (exp_pos (-β*R)).le))
  have hu₁ : exp (-η*R) ≤ exp (-β*R) := exp_rate hR (min_le_left ..)
  have hu₂ : exp (-pathRate*R) ≤ exp (-β*R) := exp_rate hR (min_le_right ..)
  rw [show 3*B*exp (-β*R) = B * (3 * exp (-β*R)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu₁,hu₂]) (zero_le_one.trans hb)

theorem DirectionDecay.exact (h : DirectionDecay F r η C) (hp : Zone r p) (hq : Zone r q)
    (hR : 0 ≤ R) (hf : Fits N M R) (he : Match x y R p q) (hd : Match x y R v u)
    (hv : ‖v‖ ≤ 2) (hu : ‖u‖ ≤ 2) :
    |fderiv ℝ (F N x) p v - fderiv ℝ (F M y) q u| ≤ C * exp (-η * R) :=
  h hp hq hR hf (he.near (exp_pos _).le) (hd.near (exp_pos _).le) hv hu

end KS.Microscopic.Path
