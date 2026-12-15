import KSRefinement.RootLocality

/-!
# Locality of first variations near a flat connection

Compactness on the cover gives the same tolerance in every direction
of sup norm at most one. No assumption on the second field is needed
away from the comparison box.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Grid Filter Topology
open scoped Classical

variable {ε : ℝ}

theorem nearby_limit {B B' : ℕ → Links} {b : Links} {u R : ℕ → ℝ}
    (h : Tendsto B atTop (𝓝 b)) (hu : Tendsto u atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (hh : ∀ n, ∀ e : Edge, (size e.1 : ℝ) < R n → gap (B' n e * (B n e)⁻¹) ≤ u n) :
    Tendsto B' atTop (𝓝 b) := by
  apply tendsto_pi_nhds.mpr
  intro e
  have ht := tendsto_pi_nhds.mp h e
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  have hv := hu.add ht
  rw [zero_add] at hv
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hv
  filter_upwards [hR.eventually (eventually_gt_atTop (size e.1 : ℝ))] with n hn
  have he := hh n e hn
  rw [gap_ratio,← dist_eq_norm] at he
  exact (dist_triangle _ (B n e) _).trans (add_le_add he le_rfl)

theorem AtFlat.locality {F : Variables → Coordinates} (hc : AtFlat F)
    (hε : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧ ∀ B B' Y, Axial.Regular u B → InBox 1 Y →
      (∀ e : Edge, (size e.1 : ℝ) < R → gap (B' e * (B e)⁻¹) ≤ u) →
      ∀ i : Fin 3, ‖F (B,0,Y) (0,i) - F (B',0,Y) (0,i)‖ ≤ ε := by
  by_contra! hn
  let d (n : ℕ) := 1 / (n+1 : ℝ)
  let R (n : ℕ) := (n+1 : ℝ)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hR : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose B B' Y hb hy hh i hi using fun n => hn (R n) (d n) (by unfold R; positivity)
    (by unfold d; positivity)
  obtain ⟨⟨b,y⟩,_,φ,hφ,hl⟩ := (isCompact_univ.prod (box_compact 1)).tendsto_subseq
    (x := fun n => (B n,Y n)) (fun n => ⟨Set.mem_univ _,hy n⟩)
  have ht := hd.comp hφ.tendsto_atTop
  have hlb : Tendsto (B ∘ φ) atTop (𝓝 b) := hl.fst_nhds
  have hly : Tendsto (Y ∘ φ) atTop (𝓝 y) := hl.snd_nhds
  have hB := regular_limit hlb ht (fun n => hb (φ n))
  have hlb' : Tendsto (B' ∘ φ) atTop (𝓝 b) :=
    nearby_limit hlb ht (hR.comp hφ.tendsto_atTop) fun n => hh (φ n)
  have hf {U : ℕ → Links} (hu : Tendsto (U ∘ φ) atTop (𝓝 b)) (j : Fin 3) :
      Tendsto (fun n => F (U (φ n),0,Y (φ n)) (0,j)) atTop (𝓝 (F (b,0,y) (0,j))) :=
    (continuous_apply (0,j)).continuousAt.tendsto.comp
      ((hc b hB y).tendsto.comp (hu.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hly)))
  have he : ∀ᶠ n in atTop, ∀ j : Fin 3,
      ‖F (B (φ n),0,Y (φ n)) (0,j) - F (B' (φ n),0,Y (φ n)) (0,j)‖ < ε := by
    refine eventually_all.mpr fun j => ?_
    exact ((hf hlb j).sub (hf hlb' j)).norm.eventually
      (gt_mem_nhds (by simpa using hε : ‖F (b,0,y) (0,j) - F (b,0,y) (0,j)‖ < ε))
  obtain ⟨n,hn⟩ := he.exists
  exact (not_lt_of_ge (hn (i (φ n))).le) (hi (φ n))

theorem base_locality (k : ℕ) (hε : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B B' : Links, Axial.Regular u B → Axial.Regular u B' →
      ∀ a, NearAt (coarsePos N T a) R u B B' → ∀ i : Source N T k,
        |baseMatrix N T k B a i - baseMatrix N T k B' a i| ≤ ε := by
  obtain ⟨R,u,hr,hu,h⟩ := (slope_cont k).locality hε
  obtain ⟨r,hs,hd⟩ := box_diff k
  refine ⟨R,min u r,hr,lt_min hu hs,?_⟩
  intro N T _ _ B B' hB hB' a ha i
  have hg := hd N T B (hB.weaken (min_le_right ..)) 0 (by simpa using hs.le)
  have hg' := hd N T B' (hB'.weaken (min_le_right ..)) 0 (by simpa using hs.le)
  let v := site a.1.1
  have hh (e : Edge) (he : (size e.1 : ℝ) < R) :
      gap (Binary.translate v B' e * (Binary.translate v B e)⁻¹) ≤ u := by
    refine (ha (shift v e) ?_).trans (min_le_left ..)
    rw [coarse_center,shift_apply]
    exact (dist_project N T _ _).trans_lt (by simpa [v] using he)
  have ht := h _ _ _ (translate_regular (hB.weaken (min_le_left ..)) v)
    (((in_array (unit i)).mono (unit_le i)).move ((2^k:ℕ) • v)) hh a.1.2
  have hz : (0 : Coordinates) = moveBy ((2^k:ℕ) • v) 0 := rfl
  unfold slopeField at ht
  dsimp only at ht
  rw [hz,variation_move,variation_move] at ht
  rw [baseMatrix,baseMatrix,hardMatrix_entry hg,hardMatrix_entry hg',array_zero]
  simp only [moveBy,shift_apply,add_zero] at ht
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ a.2).trans ht

end KS.Flat
