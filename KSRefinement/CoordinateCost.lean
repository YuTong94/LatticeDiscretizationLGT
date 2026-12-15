import KSRefinement.RootCurvature

/-!
# Energy cost of a single coordinate perturbation

Both fields agree at every link except the translated copies of a
single free bond. The weighted tail controls their difference at a
distant root. Summation preserves quadratic smallness in curvature.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Trial Block Grid Real Finset
open scoped Classical

variable {S : Schedule} {N T k : ℕ} [NeZero N] [NeZero T] {μ t δ D : ℝ} {v : Jets}

theorem coordinate_agree (B : Links) (x : Source N T k → ℝ) (i : Source N T k) (s : ℝ)
    (z : Point (N*2^k) (T*2^k)) (e : Edge)
    (he : (size (e.1 - site z):ℝ) < dist (finePos N T k i) (rootPos N T k z)) :
    background N T k B (x + s • unit i) e = background N T k B x e := by
  have hn : project (N*2^k) (T*2^k) e.1 ≠ i.1.val.1 := by
    intro h
    rw [fine_center h,rootPos] at he
    exact (not_le.mpr he) ((dist_project N T _ _).trans (Nat.cast_le.mpr (cell_dist (by positivity) _ _)))
  simp only [background,Cube.realize,array_line,Pi.add_apply,Pi.smul_apply,
    array_unit_zero _ _ hn,smul_zero,add_zero]

theorem coordinate_cost (hm : 0 < μ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B : Links,
      ∀ {D : ℝ} {v : Jets}, (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ x (i : Source N T k) (s : ℝ),
        Axial.Regular δ (background N T k B x) →
        Axial.Regular δ (background N T k B (x + s • unit i)) →
        let F := rootedTotal N T k μ t v ∘ background N T k B
        |F (x + s • unit i) - F x| ≤ D*C*δ^2 := by
  obtain ⟨G,hg,hp⟩ := root_growth k (half_pos hm)
  let L := rootBudget (half_pos hm)
  have hl : 0 ≤ L := rootBudget_nonneg _
  refine ⟨2 * exp (μ/2) * L * G,by positivity,?_⟩
  intro N T _ _ B D v hv t ht δ hd hd' x i s hx hy
  have hD := (norm_nonneg _).trans (hv principal)
  let U := background N T k B (x + s • unit i)
  let V := background N T k B x
  let c := 2 * D * exp (μ/2) * L * δ^2
  have hc : 0 ≤ c := by unfold c; positivity
  have he (z : Point (N*2^k) (T*2^k)) :
      |scaledRoot μ t v (site z) U - scaledRoot μ t v (site z) V| ≤
        c * exp (-(μ/2)*dist (finePos N T k i) (rootPos N T k z)) := by
    obtain ⟨w,hw,he⟩ := root_tail hm (dist (finePos N T k i) (rootPos N T k z)) hv
    have ha := he t (site z) U V (coordinate_agree B x i s z)
    rw [show scaledRoot μ t v (site z) U - scaledRoot μ t v (site z) V =
      scaledRoot (μ/2) t w (site z) U - scaledRoot (μ/2) t w (site z) V by linarith only [ha]]
    refine (abs_sub _ _).trans ((add_le_add (scaled_curvature (half_pos hm) hw ht hd hd' hy _)
      (scaled_curvature (half_pos hm) hw ht hd hd' hx _)).trans_eq ?_)
    unfold c L
    ring
  dsimp only [Function.comp_apply,rootedTotal]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => he z).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hp N T _) hc).trans_eq (by unfold c; ring)

theorem coordinate_trial (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B m,
      ∀ {t : ℝ}, |t| ≤ 1 → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1/13 → Axial.Regular δ B →
      ∀ i : Source N T k,
        |freeEnergy A m t B (δ • unit i) - freeEnergy A m t B (0 : Source N T k → ℝ)| ≤
          C*δ^2 := by
  obtain ⟨D,hd,hv⟩ := A.initial hA
  obtain ⟨C,hc,hu⟩ := coordinate_cost S.positive k
  refine ⟨D*C*13^2,by positivity,?_⟩
  intro N T _ _ B m t ht δ hδ hδ' hb i
  have hr {x : Source N T k → ℝ} (hx : ‖x‖ ≤ δ) :
      Axial.Regular (13*δ) (background N T k B x) := by
    rw [show 13*δ = 12*δ+δ by ring]
    exact background_regular hb hδ hx
  have he := hu N T B (hv m) ht (δ := 13*δ) (by positivity) (by linarith only [hδ'])
    0 i δ (hr (by simpa)) (hr (by simp [norm_smul,unit_norm,abs_of_nonneg hδ]))
  rw [zero_add] at he
  exact he.trans_eq (by ring)

end KS.Flat
