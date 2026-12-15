import KSRefinement.FreeEventDensity

/-!
# Reading the free links of a physical step

Reindex a fine field by the product of its coarse periods and the
blocking factor. Projection to the coarse endpoint factors exactly
through this map.
-/
noncomputable section
namespace KS.Flat
open Wilson Cube Grid Torus MeasureTheory Decay Set Filter Topology
open scoped Classical ENNReal NNReal Matrix
set_option synthInstance.maxSize 2048

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {r d a σ g η C b c : ℝ} {t : ℝ≥0} {V : (Fine N T k → SU2) → ℝ}
  {E : Set (Fine N T k → SU2)} {B : Bond N T → SU2}

variable {M P : ℕ} [NeZero M] [NeZero P]

def alignedFree (k : ℕ) (hm : N*2^k = M) (hp : T*2^k = P) :=
  takeFree (2^k) ∘ align hm.symm hp.symm

omit [NeZero N] [NeZero T] [NeZero M] [NeZero P] in
theorem alignedFree_continuous (hm : N*2^k = M) (hp : T*2^k = P) :
    Continuous (alignedFree k hm hp) :=
  (cont_takeFree _ _ _).comp (continuous_align hm.symm hp.symm)

omit [NeZero N] [NeZero T] in
theorem aligned_endpoint (hm : N*2^k = M) (hp : T*2^k = P) (U : SpaceTime M P) :
    freeEndpoint N T k (alignedFree k hm hp U) = sample N T (Binary.raw^[k] (lift U)) := by
  subst M P
  change sample N T (Binary.raw^[k] (lift (insertFree (takeFree (2^k) U)))) = _
  rw [reinsert (by positivity) (dvd_mul_left ..) (dvd_mul_left ..),
    grid_lift (by positivity) (dvd_mul_left ..) (dvd_mul_left ..),fixed_raw]

theorem BlockRadius.aligned_events (h : BlockRadius k r d a σ g η C)
    (hm : N*2^k = M) (hp : T*2^k = P)
    (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2) (ht : t ≠ 0)
    {W : SpaceTime M P → ℝ} (hW : Continuous W) (hw : ∀ U, 0 ≤ W U) :
    Transport.EventDensity ((productHaar M P).withDensity
      (fun U => ENNReal.ofReal ((Trial.support M P b).indicator W U)))
      (productHaar N T) (fun U => sample N T (Binary.raw^[k] (lift U)))
      (alignedFree k hm hp) (Trial.support N T c)
      (eventValue k r d b c t (treeWeight (2^k) (W ∘ align hm hp))) := by
  have he := funext (aligned_endpoint hm hp)
  change freeEndpoint N T k ∘ alignedFree k hm hp = _ at he
  rw [← he]
  subst M P
  intro E hE
  obtain ⟨hf,hh⟩ := h.free_event hb hc ht hW hw hE
  have hr := (cont_takeFree (N*2^k) (T*2^k) (2^k)).measurable
  have hq : Measurable (freeEndpoint N T k) :=
    (Torus.chart N T).cont_back.measurable.comp (block_measurable k N T)
  have hd := (hW.measurable.indicator (Trial.support_measurable _ _ b)).ennreal_ofReal
  rw [Cube.freeLaw,← weighted_free (by positivity) (dvd_mul_left ..) (dvd_mul_left ..) hd,
    Measure.restrict_map hr hE.measurableSet,Measure.map_map hq hr] at hh
  exact ⟨hf,hh⟩

end KS.Flat
