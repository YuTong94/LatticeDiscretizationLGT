import KSRefinement.TangentLaws
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Periodicizing a bounded test field

The signed representatives eventually read every fixed tuple exactly.
The fields remain uniformly bounded, so even a coefficient array of
infinite support has converging evaluations by dominated convergence.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology Rooted Iteration Finset
open Cover (Edge Field Component Site Child)
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {c μ : ℝ} {k m i n : ℕ} {d : Degree 5}

def periodicProbe (i : ℕ) (x : LogField) : LogField :=
  ⟨fun e => x (readEdge i e.1,e.2),
    memℓp_infty ⟨‖x‖,by
      rintro _ ⟨e,rfl⟩
      exact lp.norm_apply_le_norm (by simp) x _⟩⟩

theorem probe_bound (i : ℕ) (x : LogField) : ‖periodicProbe i x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_le (norm_nonneg _) (fun _ => lp.norm_apply_le_norm (by simp) x _)

theorem probe_exact (x : LogField) (e : Component) :
    ∀ᶠ i in atTop, periodicProbe i x e = x e := by
  filter_upwards [eventually_ge_atTop (2*Cover.size e.1.1)] with i hi
  have hh := Nat.lt_succ_of_le hi
  change x ((signedSite (project (i+1) (i+1) e.1.1),e.1.2),e.2) = _
  rw [signed_small hh hh le_rfl]

theorem probe_limit (hμ : 0 < μ) (v : Coeff Component n) (x : LogField) :
    Tendsto (fun i => form hμ 0 Cover.radius n v (fun _ => periodicProbe i x)) atTop
      (𝓝 (form hμ 0 Cover.radius n v (fun _ => x))) := by
  let L := fun z : Fin n → Component => v z • basisForm μ 0 Cover.radius z
  let F := fun (y : LogField) (z : Fin n → Component) => L z (fun _ => y)
  have hs : Summable (fun z => ‖L z‖) := (form_mass hμ 0 Cover.radius v).summable
  have he (y : LogField) : form hμ 0 Cover.radius n v (fun _ => y) = ∑' z, F y z :=
    (form_sum hμ 0 Cover.radius v (fun _ => y)).tsum_eq.symm
  simp only [he]
  refine tendsto_tsum_of_dominated_convergence (f := fun i => F (periodicProbe i x))
    (hs.mul_right (‖x‖^n)) (fun z => ?_) (Eventually.of_forall fun i z => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.mpr (fun j => probe_exact x (z j))] with i hi
    simp only [F,L,ContinuousMultilinearMap.smul_apply,basisForm,monomial_apply,hi]
  have hh := (L z).le_opNorm_mul_prod_of_le
    (m := fun _ => periodicProbe i x) (fun _ => probe_bound i x)
  simpa only [prod_const,card_univ,Fintype.card_fin] using hh

theorem channel_periodic (i : ℕ) (x : LogField) (a : Fin 3) :
    liftGrid (channel (sampleAngles i x) a) = channel (periodicProbe i x) a := rfl

theorem tangent_row (hc : 0 < c) (k m i : ℕ) (x : LogField) (z : Site) (e : Component) :
    treeRow z e (tangentMinimum c k m i x) =
      Cover.tree (Flat.move z (Block.angular (2^m) (2^k) c (channel (periodicProbe i x) e.2))) e.1 := by
  rw [treeRow,linearInput,tangentMinimum,gaussLift,channel_ch,
    ← strips_curl,← strips_curl (Flat.move z (Block.angular _ _ _ _)),
    curl_move,curl_move,curl_gaussUp hc (by positivity),channel_periodic]

end KS.Tile.ShellChart
