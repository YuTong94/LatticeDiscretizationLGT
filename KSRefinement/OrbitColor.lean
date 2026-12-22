import KSRefinement.OrbitResponse

/-!
# Recovering color invariance after an update

Only the previous ratio is used in the gauge argument. The canonical
normalized array at the new degree is uniquely characterized by the
local tests, so the physically matched coefficient inherits symmetry.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial Tile Filter Topology
open Cover (Component)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S T : Schedule} {A : Interaction S} {B : Interaction T}
  {μ ν p q : ℝ} {m k n : ℕ} {d e : Degree 5} {X : ℕ → Jets} {v : Jets}

variable {hA : A.Regular} {hp : 0 < μ} {hl : μ ≤ S.μ} {y : ℕ → Space Component d}
  {F : Interaction (S.withWeight hp hl)} {hF : F.Regular}

theorem Interaction.Matched.color (h : Interaction.Matched hA d)
    (hk : 0 < k) (hk' : k ≤ S.k) (hm : m = 0 ∨ k = S.k)
    (hc : Canonical (A.atRatio (m+k) d)) (hi : ColorInvariant S.μ (A.atRatio m))
    (z a U) :
    density S.μ (A.atRatio (m+k) d) z (Axial.gauge (fun _ => a) U) =
      density S.μ (A.atRatio (m+k) d) z U := by
  obtain ⟨c,hh⟩ := (charts A hA k).stationary_output hA (charts_adequate A hA k)
  obtain ⟨w,hw,_,he,hg,_⟩ := hh _ (half_pos c.pos) (half_lt_self c.pos)
  have ht := hc.same (hw m d) S.positive (half_pos c.pos) (fun x hx =>
    (h k hk hk' m hm x hx).symm.trans (he m d x hx))
  rw [ht.density S.positive (half_pos c.pos),ht.density S.positive (half_pos c.pos)]
  exact hg m hi d z a U

theorem Schedule.previous (S : Schedule) (hm : 0 < m) :
    ∃ j k, 0 < k ∧ k ≤ S.k ∧ (j = 0 ∨ k = S.k) ∧ j+k = m := by
  rcases le_or_gt m S.k with h|h
  · exact ⟨0,m,hm,h,Or.inl rfl,zero_add m⟩
  exact ⟨m-S.k,S.k,S.steps,le_rfl,Or.inr rfl,Nat.sub_add_cancel h.le⟩

theorem fill_color (H : PartialOrbit hA p n) (h : Correction hA hp hl q d y)
    (he : F.atRatio = fillOrbit A hl d y) (hm : Interaction.Matched hF d)
    (r : ℕ) : ColorInvariant μ (F.atRatio r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro e z a U
    by_cases hx : r = 0 ∨ e ≠ d
    · have ht : SameTensor Cover.radius S.μ μ (A.atRatio r e) (F.atRatio r e) := by
        rw [he]
        rcases hx with hx|hx
        · subst r
          exact fill_zero h e
        rw [fill_other _ _ _ hx]
        exact reweight_same Cover.radius hl _
      rw [← ht.density S.positive hp,← ht.density S.positive hp]
      exact H.invariant r e z a U
    obtain ⟨hr,hde⟩ := not_or.mp hx |>.imp id not_not.mp
    subst e
    obtain ⟨j,k,hk,hk',hj,hr'⟩ := S.previous (Nat.pos_of_ne_zero hr)
    subst r
    have hc := fill_canonical H h (j+k) d
    rw [← he] at hc
    exact hm.color hk hk' hj hc (ih j (by omega)) z a U

end KS.Block
