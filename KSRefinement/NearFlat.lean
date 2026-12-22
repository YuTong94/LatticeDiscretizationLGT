import KSRefinement.ConstraintVariation
import KSRefinement.TileEvent

/-!
# Compactness near flat connections on the whole cover

Every bounded sequence of directions has a pointwise convergent
subsequence, jointly with the background. If the plaquette bound
vanishes the limiting connection is flat. No lower bound on either
period is required.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Cube Filter Topology

abbrev Variables := Links × Coordinates × Coordinates

def InBox (r : ℝ) (X : Coordinates) := ∀ e, ‖X e‖ ≤ r

theorem InBox.move {X : Coordinates} {r : ℝ} (h : InBox r X) (v : Site) :
    InBox r (moveBy v X) := fun e => h (shift v e)

theorem InBox.mono {X : Coordinates} {r s : ℝ} (h : InBox r X) (hrs : r ≤ s) :
    InBox s X := fun e => (h e).trans hrs

theorem box_compact (r : ℝ) : IsCompact {X : Coordinates | InBox r X} := by
  have h := isCompact_pi_infinite (ι := Edge) (X := fun _ => Color)
    (s := fun _ => Metric.closedBall 0 r) (fun _ => isCompact_closedBall 0 r)
  simpa only [Metric.mem_closedBall,dist_zero_right,InBox] using h

theorem face_gap_continuous (x : Site) (i j : Fin 3) :
    Continuous (fun B => gap (face B x i j)) :=
  ((continuous_subtypeVal.comp (Tile.face_continuous x i j)).sub continuous_const).norm

theorem flat_compact : IsCompact {B : Links | Axial.Regular 0 B} := by
  suffices IsClosed {B : Links | Axial.Regular 0 B} from this.isCompact
  simp only [Axial.Regular,Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le (face_gap_continuous x i j) continuous_const

theorem regular_limit {B : ℕ → Links} {b : Links} {d : ℕ → ℝ}
    (hb : Tendsto B atTop (𝓝 b)) (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n, Axial.Regular (d n) (B n)) : Axial.Regular 0 b := by
  intro x i j
  have he := ((face_gap_continuous x i j).tendsto b).comp hb
  exact le_of_tendsto_of_tendsto' he hd (fun n => h n x i j)

theorem uniform_near_flat {P : Variables → Prop}
    (h : ∀ B, Axial.Regular 0 B → ∀ Y, InBox 1 Y → ∀ᶠ p in 𝓝 ((B,0,Y) : Variables), P p) :
    ∃ r : ℝ, 0 < r ∧ ∀ B X Y, Axial.Regular r B → InBox r X → InBox 1 Y → P (B,X,Y) := by
  by_contra! hn
  let d (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose B X Y hb hx hy hp using fun n => hn (d n) (by unfold d; positivity)
  obtain ⟨⟨b,y⟩,⟨_,hY⟩,φ,hφ,hl⟩ := (isCompact_univ.prod (box_compact 1)).tendsto_subseq
    (x := fun n => (B n,Y n)) (fun n => ⟨Set.mem_univ _,hy n⟩)
  have ht := hd.comp hφ.tendsto_atTop
  have hlb : Tendsto (B ∘ φ) atTop (𝓝 b) := hl.fst_nhds
  have hly : Tendsto (Y ∘ φ) atTop (𝓝 y) := hl.snd_nhds
  have hB := regular_limit hlb ht (fun n => hb (φ n))
  have hX : Tendsto (X ∘ φ) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun e => ?_
    change Tendsto (fun n => X (φ n) e) atTop (𝓝 0)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => hx (φ n) e) ht)
  have hc : Tendsto (fun n => (B (φ n),X (φ n),Y (φ n))) atTop (𝓝 (b,0,y)) :=
    hlb.prodMk_nhds (hX.prodMk_nhds hly)
  obtain ⟨n,hh⟩ := (hc.eventually (h b hB y hY)).exists
  exact hp (φ n) hh

theorem translate_regular {B : Links} {δ : ℝ} (hb : Axial.Regular δ B) (v : Site) :
    Axial.Regular δ (Binary.translate v B) := by
  intro x i j
  simpa only [face,Binary.translate,shift_apply,shift_step] using hb (v+x) i j

end KS.Flat
