import KSRefinement.StationaryOrder

/-!
# Direct response of an inherited loop layer on a finite torus

Insert the change in the current tensor at the old stationary field.
Terms earlier in the same layer cancel. Terms of larger tensor degree
do not contribute to the rescaled limit.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Rooted Iteration
open Cover (Component Site)
variable {W : Schedule} {B : Interaction W} (P : ShellChart B k) {i : ℕ}

variable {d : Degree 5} {v : Space Component d} {μ ν : ℝ} {a b : Jets}
local instance : Fintype (Degree 5) := Fintype.ofFinite _

def LayerChange (μ ν : ℝ) (a b : Jets) (d : Degree 5) (v : Space Component d) : Prop :=
  (∀ e : Degree 5, e.ell = d.ell → e.k < d.k →
    SameTensor Cover.radius μ ν (a e) (b e)) ∧
  ∀ z U, density ν (b d) z U - density μ (a d) z U = density ν v z U

theorem change_reweight (hp : 0 < ν) (hl : ν ≤ S.μ)
    (h : ∀ e, e.Earlier d → SameTensor Cover.radius S.μ ν (a e) (b e))
    (he : b d = reweight Cover.radius hl d.k (a d) + v) :
    LayerChange S.μ ν a b d v := by
  refine ⟨fun e he hk => h e (.inr ⟨he,hk⟩),fun z U => ?_⟩
  rw [(reweight_same Cover.radius hl (a d)).density S.positive hp,← density_sub hp,he,
    add_sub_cancel_left]

theorem principal_change (hμ : 0 < μ) (a : Jets) :
    LayerChange μ μ (fun _ => 0) a principal (a principal) := by
  refine ⟨fun e _ hk => False.elim ((not_lt_of_ge e.minDeg) hk),fun z U => ?_⟩
  rw [← density_sub hμ,sub_zero]

def layer (μ : ℝ) (a : Jets) (j : ℕ) (z : Site) (U : Links) :=
  scaledRoot μ 1 (loopJet a j) z U

theorem layer_classical (μ : ℝ) (a : Jets) (z : Site) (U : Links) :
    layer μ a 0 z U = scaledRoot μ 0 a z U := by
  unfold layer scaledRoot
  refine sum_congr rfl fun d _ => ?_
  rw [loopJet_density,one_pow,one_mul]
  by_cases he : d.ell = 0
  · rw [ite_eq_left he,he,pow_zero,one_mul]
  rw [ite_eq_right he,zero_pow he,zero_mul]

theorem scaled_empty (hμ : 0 < μ) (z : Site) (U : Links) :
    scaledRoot μ 0 (fun _ => 0) z U = 0 := by
  unfold scaledRoot
  apply sum_eq_zero
  intro d _
  rw [Axial.value hμ,map_zero,_root_.zero_apply,mul_zero]

theorem layer_limit (hA : A.Regular) (m i : ℕ) (x : LogField) (z : Site)
    (hμ : 0 < μ) (hν : 0 < ν) (h : LayerChange μ ν a b d v) :
    Tendsto (fun t : ℝ =>
      (layer ν b d.ell z (Q.fieldAtMin m (cubeInput i (t • x))) -
       layer μ a d.ell z (Q.fieldAtMin m (cubeInput i (t • x)))) / t^d.k)
      (𝓝[≠] 0) (𝓝 (tangentDensity hν v z (tangentMinimum S.c k m i x))) := by
  let U := fun t : ℝ => Q.fieldAtMin m (cubeInput i (t • x))
  let c := tangentDensity hν v z (tangentMinimum S.c k m i x)
  let F (e : Degree 5) (t : ℝ) :=
    (if e.ell = d.ell then density ν (b e) z (U t) - density μ (a e) z (U t) else 0) / t^d.k
  have hf (e : Degree 5) : Tendsto (F e) (𝓝[≠] 0) (𝓝 (if e = d then c else 0)) := by
    by_cases he : e = d
    · subst e
      simp only [F,ite_true,h.2]
      exact Q.density_limit hA m i x hν v z
    rw [ite_eq_right he]
    by_cases hl : e.ell = d.ell
    · simp only [F,ite_eq_left hl]
      rcases lt_trichotomy e.k d.k with hk|hk|hk
      · simp only [(h.1 e hl hk).density hμ hν,sub_self,zero_div]
        exact tendsto_const_nhds
      · exact False.elim (he (rank_unique (by unfold Degree.rank; rw [hl,hk])))
      simpa only [← sub_div,sub_zero,U] using
        (Q.higher_limit hA m i x hν (b e) z hk).sub (Q.higher_limit hA m i x hμ (a e) z hk)
    simp only [F,ite_eq_right hl,zero_div]
    exact tendsto_const_nhds
  have hs := tendsto_finsetSum univ (fun e _ => hf e)
  rw [sum_ite_eq',ite_eq_left (mem_univ _)] at hs
  refine hs.congr' (Eventually.of_forall fun t => ?_)
  simp only [layer,scaledRoot,one_pow,one_mul,loopJet_density,← sum_sub_distrib,
    Finset.sum_div,F,U]
  apply sum_congr rfl
  intro e _
  split <;> simp

end KS.Tile.ShellChart
