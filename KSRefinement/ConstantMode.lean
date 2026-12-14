import KSRefinement.SlabGauge

/-!
# The harmonic sector is reproduced exactly

The origin alias is already in the specified gauge. This includes
the constant flat directions on every finite torus.
-/

noncomputable section
namespace KS.Slab
open Fiber Strip Real Finset
open Cover (Edge Site)
open Tent (origin)

variable {N : ℕ} {c : ℝ}

theorem zero_box : ∀ i, |(0:Momentum) i| ≤ π := by simp [pi_pos.le]

theorem zero_link (hN : 0 < N) (i : Dir) : Tent.link N 0 i = 1 := by
  simp [Tent.link,Tent.vertex,Tent.tent,Tent.box_zero hN]

theorem zero_gradient (hN : 0 < N) (i : Dir) : q 0 (origin hN) i = 0 := by simp [q]

theorem harmonic (hc : 0 < c) (hN : 0 < N) (v : Vector) :
    Strip.lift N c (center 0) v = place (origin hN) v := by
  have hl : L N 0 (place (origin hN) v) = v := by
    have he : place (origin hN) v = principal hN 0 v := by
      apply PiLp.ext
      rintro ⟨m,i⟩
      simp [principal,zero_link hN]
    exact he.symm ▸ principal_right hN zero_box v
  have hz : curl N 0 (place (origin hN) v) = 0 := by
    apply PiLp.ext
    rintro ⟨m,i,j⟩
    by_cases h : m = origin hN <;> simp [h,zero_gradient hN]
  have hd : divergence N 0 (place (origin hN) v) = 0 := by
    apply PiLp.ext
    intro m
    by_cases h : m = origin hN <;> simp [h,zero_gradient hN]
  rw [lift_real hc hN zero_box]
  apply Eq.symm
  apply (quadratic N hc 0).minimizing_unique hN zero_box hl
  · rw [value,(quadratic N hc 0).annihilate hz,inner_zero_right,Complex.zero_re]
    exact (quadratic N hc 0).nonneg _
  rw [hd,map_zero]

theorem harmonic_wave (hc : 0 < c) (hN : 0 < N) (v : Vector) (x : Site) (i : Dir) :
    reconstruct N c x i v (center 0) = v i := by
  simp [reconstruct,harmonic hc hN,mul_ite,plane]

theorem reproduce (hc : 0 < c) (hN : 0 < N) (a : Edge) (v : Dir → ℝ) :
    HasSum (fun b => physical N c a b * v b.2) (v a.2) := by
  apply Complex.hasSum_ofReal.mp
  have hh := plane_action hc hN a 0 (eu (fun j => v j))
  simpa [harmonic_wave hc hN,character,center] using hh

end KS.Slab
