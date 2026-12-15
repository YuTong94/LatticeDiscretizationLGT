import KSRefinement.WilsonInitialGap

/-!
# Exact comparison of the two mild equations

After restarting, the source difference splits into the response
on the coarse grid and the nonlinear consistency defect. The two
linear restriction commutators are kept separate from this response.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Finset Smooth Set
variable {M m : ℕ} [NeZero M] {f : Data N} {a : Vertex N} {b : Vertex M} {A B E K t τ : ℝ}
open Real
variable {Y : ℝ → Data N} {δ u : ℝ}
variable {Z : ℝ → Data M} {g : Data M} {s : ℝ}
namespace Restart

def source (Y : ℝ → Data N) (δ u : ℝ) := nonlinear (Y (u+δ))

def pulled (M m : ℕ) [NeZero M] (Y : ℝ → Data N) (δ u : ℝ) :=
  sample M N m (source Y δ u)

def sampledSource (M m : ℕ) [NeZero M] (Y : ℝ → Data N) (δ u : ℝ) :=
  nonlinear (sample M N m (Y (u+δ)))

def response (m : ℕ) (Y : ℝ → Data N) (Z : ℝ → Data M) (δ : ℝ) :=
  source Z δ - sampledSource M m Y δ

def defect (M m : ℕ) [NeZero M] (Y : ℝ → Data N) (δ : ℝ) :=
  sampledSource M m Y δ - pulled M m Y δ

def linearError (M m : ℕ) [NeZero M] (Y : ℝ → Data N) (δ t : ℝ) :=
  commutator M m (t-δ) (Y δ) + convError M m (source Y δ) (t-δ)

variable (h : Restart f g Y Z m K τ δ)
include h

theorem fine_source (ht : t ∈ Icc δ τ) : ContinuousOn (source Y δ) (Icc 0 (t-δ)) :=
  (h.fine.equation.mono (Icc_subset_Icc h.pos.le ht.2)).restart.forcing

theorem coarse_source (ht : t ∈ Icc δ τ) : ContinuousOn (source Z δ) (Icc 0 (t-δ)) :=
  (h.coarse.equation.mono (Icc_subset_Icc h.pos.le ht.2)).restart.forcing

theorem sample_source (ht : t ∈ Icc δ τ) :
    ContinuousOn (sampledSource M m Y δ) (Icc 0 (t-δ)) :=
  (nonlinear_continuous M).comp_continuousOn ((sample M N m).continuous.comp_continuousOn
    (h.fine.continuous.comp (continuousOn_id.add continuousOn_const)
      (fun _ hu => Icc_subset_Icc h.pos.le ht.2 (restart_maps δ t hu))))

theorem pulled_source (ht : t ∈ Icc δ τ) : ContinuousOn (pulled M m Y δ) (Icc 0 (t-δ)) :=
  (sample M N m).continuous.comp_continuousOn (h.fine_source ht)

theorem response_cont (ht : t ∈ Icc δ τ) : ContinuousOn (response m Y Z δ) (Icc 0 (t-δ)) :=
  (h.coarse_source ht).sub (h.sample_source ht)

theorem defect_cont (ht : t ∈ Icc δ τ) : ContinuousOn (defect M m Y δ) (Icc 0 (t-δ)) :=
  (h.sample_source ht).sub (h.pulled_source ht)

theorem identity (ht : t ∈ Icc δ τ) :
    distanceAt m Y Z t = P M (t-δ) (distanceAt m Y Z δ) +
      (Flow.picard (P M) (response m Y Z δ) (t-δ) +
        Flow.picard (P M) (defect M m Y δ) (t-δ)) - linearError M m Y δ t := by
  have hf : sample M N m (Y t) = P M (t-δ) (sample M N m (Y δ)) +
      Flow.picard (P M) (pulled M m Y δ) (t-δ) + linearError M m Y δ t :=
    (h.fine.equation.mono (Icc_subset_Icc h.pos.le ht.2)).sampled ht.1
  have hg : Z t = P M (t-δ) (Z δ) + Flow.picard (P M) (source Z δ) (t-δ) :=
    (h.coarse.equation.mono (Icc_subset_Icc h.pos.le ht.2)).duhamel ht.1
  rw [distanceAt,hf,hg,distanceAt,map_sub,response,defect,
    picard_sub (h.coarse_source ht) (h.sample_source ht) (sub_nonneg.mpr ht.1),
    picard_sub (h.sample_source ht) (h.pulled_source ht) (sub_nonneg.mpr ht.1)]
  abel

end Restart
end KS.SpatialFlow.Local
