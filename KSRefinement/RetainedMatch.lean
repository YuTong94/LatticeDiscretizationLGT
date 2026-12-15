import KSRefinement.RetainedDecay

/-!
# Heat evolution at the common comparison time

The estimates on the two terminal bands share the same retained
field. The inequality holds for every controlled choice of the
terminal data and the allowed reconstruction residuals.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
variable {u : R.Fields} {α : ℝ}
open SpatialHeat (heat restrict)
variable {m : ℕ}

def matchFactor (R : Route N T n k) (h : Kernels hA k ρ) (m : ℕ) (D C : ℝ) :=
  R.cutFactor h m C + retainedCost S * R.historySize h D C + R.cutFactor h m C

def spatialHeat (R : Route N T n k) (i : ℕ) (a : Fin 2) (d : Fin 3) (u : R.Fields) (t : ℝ) :=
  heat (R.width i) t ((R.component i a d).pick (u i))

def Match (R : Route N T n k) (i j : ℕ) (a : Fin 2) (d : Fin 3) (u : R.Fields) (B : ℝ) :=
  ‖R.spatialHeat j a d u (R.matchTime j) -
    restrict (R.width j) (R.width i) (R.meshRatio i j) (R.spatialHeat i a d u (R.matchTime j))‖ ≤
      B * R.spacing j^(149/1000:ℝ)

theorem Controlled.initial_size (hw : R.Controlled hA ρ D C u x) (h : Kernels hA k ρ)
    (hC : 0 ≤ C) : 0 ≤ R.historySize h D C :=
  add_nonneg (add_nonneg ((norm_nonneg _).trans (hw.retained hC 0)) h.drawLinear_nn)
    h.drawPair_nn

theorem Controlled.match_bound (hw : R.Controlled hA ρ D C u x) (h : Kernels hA k ρ)
    (hx : x ∉ R.overflow) (hC : 0 ≤ C) (hi : i ≤ j) (hc : R.CutLevel j l)
    (a : Fin 2) (d : Fin 3) (ha : (R.component i a d).Cut h m C l u)
    (hb : (R.component j a d).Cut h m C l u) :
    R.Match i j a d u (R.matchFactor h m D C) := by
  let t := R.matchTime j
  let I := restrict (R.width j) (R.width i) (R.meshRatio i j)
  let F := fun r => heat (R.width r) t ((R.component r a d).pick (R.propagate S r l (u l)))
  have ht := R.matchTime_mem j
  have h₁ : ‖I (R.spatialHeat i a d u t) - I (F i)‖ ≤
      R.cutFactor h m C * R.spacing j^(149/1000:ℝ) := by
    rw [← map_sub]
    exact (SpatialHeat.restrict_le ..).trans ((ha t ht).trans (hc.cut_bound h m hC
      (R.match_length i j)))
  have h₂ : ‖I (F i) - F j‖ ≤
      retainedCost S * R.historySize h D C * R.spacing j^(149/1000:ℝ) := by
    refine (hw.compare_retained h hx hC hi hc.lower hc.upper a d ht.1).trans ?_
    rw [retainedError,mul_assoc (retainedCost S * R.historySize h D C)]
    exact mul_le_mul_of_nonneg_left hc.decay_retained
      (mul_nonneg (retainedCost_nonneg _) (hw.initial_size h hC))
  have h₃ : ‖F j - R.spatialHeat j a d u t‖ ≤ R.cutFactor h m C * R.spacing j^(149/1000:ℝ) := by
    rw [norm_sub_rev]
    exact (hb t ht).trans (hc.cut_bound h m hC (R.match_length j j))
  rw [Match,norm_sub_rev,matchFactor,add_mul,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F j) _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (I (F i)) _).trans (add_le_add h₁ h₂)) h₃)

theorem match_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hi : i ≤ j) (hj : j ≤ R.J) (hy : 3*R.final ≤ level N (R.L j).i)
    (hm : 300 ≤ m) (D : ℝ) (hC : 0 ≤ C) (a : Fin 2) (d : Fin 3) :
    WithFailure R.joint (20*exp (-(m:ℝ))) (fun x => x ∉ R.overflow → ∀ u : R.Fields,
      R.Controlled hA ρ D C u x → R.Match i j a d u (R.matchFactor h m D C)) := by
  obtain ⟨l,hl⟩ := cut_of_level hj hy
  have he := (physical_cut_uniform h hc (R.component i a d) (hi.trans hl.lower) hl.upper hm D hC).and
    (physical_cut_uniform h hc (R.component j a d) hl.lower hl.upper hm D hC)
  refine (he.weaken (by apply le_of_eq; ring)).imp ?_
  rintro x ⟨ha,hb⟩ hx u hw
  exact hw.match_bound h hx hC hi hl a d (ha _ hw) (hb _ hw)

end KS.Tile.Route
