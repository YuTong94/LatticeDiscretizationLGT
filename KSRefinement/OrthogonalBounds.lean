import KSRefinement.NormalSection

/-!
# Uniform orthogonal splitting for the periodic hard constraint

For each grouping the radius, spectral gap, exponent and all row
bounds precede the lattice dimensions and the choice of connection.
Taking the base point to be zero gives the matrices used in (5).
-/
noncomputable section
namespace KS.Flat
open Axial Decay
open Grid (Repeats)
open scoped Matrix Classical

structure OrthogonalBounds {N T k : ℕ} [NeZero N] [NeZero T]
    (B : Links) (x : Source N T k → ℝ) (g η C : ℝ) : Prop where
  diff : DifferentiableAt ℝ (hard N T k B) x
  gap : let L := hardMatrix N T k B x
        Gap g (L*Lᵀ)
  right : let L := hardMatrix N T k B x
          L * normal L = 1
  inverse : let L := hardMatrix N T k B x
            ExpRows (coarsePos N T) (coarsePos N T) η C (L*Lᵀ)⁻¹
  sectionRows : ExpRows (finePos N T k) (coarsePos N T) η C (normal (hardMatrix N T k B x))
  sectionColumns : ExpRows (coarsePos N T) (finePos N T k) η C (normal (hardMatrix N T k B x))ᵀ
  projection : ExpRows (finePos N T k) (finePos N T k) η C (flatProjection (hardMatrix N T k B x))
  kernel : ExpRows (finePos N T k) (finePos N T k) η C (1-flatProjection (hardMatrix N T k B x))
  orthogonal : let L := hardMatrix N T k B x
               let P := flatProjection L
               ∀ v, L *ᵥ ((1-P) *ᵥ v) = 0 ∧ mass v = mass ((1-P) *ᵥ v) + mass (P *ᵥ v)

theorem orthogonal_rows (k : ℕ) :
    ∃ r g η C : ℝ, 0 < r ∧ 0 < g ∧ 0 < η ∧ η ≤ 1 ∧ 0 < C ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Repeats N T B → Axial.Regular r B →
        ∀ x : Source N T k → ℝ, ‖x‖ ≤ r → OrthogonalBounds B x g η C := by
  obtain ⟨r,g,hr,hg,hG⟩ := small_gram k
  obtain ⟨s,M,hs,hm,hM⟩ := jacobian_rows k
  let θ := min 1 (g/2 / (M*M))
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ 1 := min_le_left ..
  have hsmall : θ * (M*M) ≤ g/2 :=
    (le_div_iff₀ (mul_pos hm hm)).mp (min_le_right ..)
  have hη : θ/2 ≤ 1 := (half_le_self ht.le).trans ht'
  obtain ⟨V,hv,hV⟩ := coarse_growth (half_pos ht)
  let D := V / (g/2)
  let C := max D (max (M*D) (1+M*D*M))
  have hd : 0 < D := div_pos hv (half_pos hg)
  have hi : D ≤ C := le_max_left ..
  have hn : M*D ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hp : 1+M*D*M ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨min r s,g,θ/2,C,lt_min hr hs,hg,half_pos ht,hη,hd.trans_le hi,?_⟩
  intro N T _ _ B hb h x hx
  have hL := hG N T B hb (h.weaken (min_le_left ..)) x (hx.trans (min_le_left ..))
  obtain ⟨hx',ha,hb'⟩ := hM N T B (h.weaken (min_le_right ..)) x (hx.trans (min_le_right ..))
  have hI := gram_inv_rows hL hg ha hb' hm.le ht.le ht' hsmall (hV N T)
  have hR := normal_right hL hg
  obtain ⟨hN,hT⟩ := normal_rows (ha.restrict hη) (hb'.restrict hη) hI hm.le hd.le (half_pos ht).le
  obtain ⟨hP,hK⟩ := projection_rows (ha.restrict hη) hN hm.le (half_pos ht).le
  exact ⟨hx',hL,hR,hI.mono hi,hN.mono hn,hT.mono hn,
    hP.mono ((le_add_of_nonneg_left zero_le_one).trans hp),hK.mono hp,
    flat_orthogonal _ _ hR⟩

end KS.Flat
