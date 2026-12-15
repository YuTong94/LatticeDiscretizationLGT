import KSRefinement.LevelChart

/-!
# A uniform chart for the actual periodic constraint

The base matrix, its normal right inverse, and the projection are
evaluated at zero. The chart and its estimates apply to all positive
periods with one choice of constants for a given grouping.
-/
noncomputable section
namespace KS.Flat
open Axial Decay Cover
open Grid (Repeats project site project_site)
open scoped Matrix Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {δ r g η C : ℝ}

def baseMatrix (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :=
  hardMatrix N T k B 0

def hardSection (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :=
  normal (baseMatrix N T k B)

def hardKernel (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :=
  1 - hardSection N T k B * baseMatrix N T k B

def hardSolve (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (r : ℝ) :=
  levelMap (baseMatrix N T k B) (hardSection N T k B) (hard N T k B) r

def originCost (k : ℕ) := coordCost * Cube.forcing k

theorem originCost_nonneg (k : ℕ) : 0 ≤ originCost k :=
  mul_nonneg coordCost_nonneg (by unfold Cube.forcing; positivity)

theorem hard_origin_bound (N T k : ℕ) [NeZero N] [NeZero T]
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ) :
    ‖hard N T k B 0‖ ≤ originCost k * δ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (originCost_nonneg k) hd)).mpr
  intro e
  rw [hard,array_zero]
  exact (norm_le_pi_norm _ _).trans (Cube.forcing_bound k hb hd _)

theorem hard_vanish (k : ℕ) (hp : Repeats N T B) (x : Source N T k → ℝ) :
    hard N T k B x = 0 ↔ Cube.constraint k B (array x) = 0 := by
  refine ⟨fun h => ?_,fun h => funext fun e => by rw [hard,h]; rfl⟩
  have hp' := Cube.constraint_period (k := k) (Z := array x) hp (Cube.inflate_period _)
  funext ⟨a,i⟩ j
  rw [hp' a (site (project N T a)) (project_site _).symm i]
  exact congrFun h ((project N T a,i),j)

theorem hard_exact (hp : Repeats N T B) (hb : Axial.Regular δ B)
    (hd : 0 ≤ δ) (hr : 0 ≤ r) (x : Source N T k → ℝ) (hx : ‖x‖ ≤ r)
    (hc : 16^k*(3*r+8*δ) < Chart.width/4) :
    hard N T k B x = 0 ↔ Binary.raw^[k] (background N T k B x) = B :=
  (hard_vanish k hp x).trans (Cube.box_iff k hb hd hr
    (fun e => (array_bound x e).trans hx) hc)

structure HardChart (N T k : ℕ) [NeZero N] [NeZero T] (B : Links)
    (r g η C : ℝ) : Prop where
  bound : OrthogonalBounds B (0 : Source N T k → ℝ) g η C
  chart : LevelChart (finePos N T k) (baseMatrix N T k B) (hardSection N T k B)
    (hard N T k B) r η
  exact : ∀ x, ‖x‖ ≤ r → (hard N T k B x = 0 ↔ Binary.raw^[k] (background N T k B x) = B)
  cost : 0 < C
  gap : 0 < g

theorem hard_chart (k : ℕ) :
    ∃ r g η C : ℝ, 0 < r ∧ 0 < g ∧ 0 < η ∧ η ≤ 1 ∧ 0 < C ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B,
        Repeats N T B → Axial.Regular r B → HardChart N T k B r g η C := by
  obtain ⟨u,g,η,C,hu,hg,hη,hη',hC,ho⟩ := orthogonal_rows k
  obtain ⟨v,hv,hs⟩ := smooth_box k
  have he : 0 < 1/2/C := by positivity
  obtain ⟨w,hw,hd⟩ := difference_rows k he
  have hwidth := Chart.width_pos
  let r := min (min u v) (min w (Chart.width / (88 * 16^k)))
  have hr : 0 < r := by unfold r; positivity
  have h1 : r ≤ u := (min_le_left ..).trans (min_le_left ..)
  have h2 : r ≤ v := (min_le_left ..).trans (min_le_right ..)
  have h3 : r ≤ w := (min_le_right ..).trans (min_le_left ..)
  have h4 : r ≤ Chart.width / (88 * 16^k) := (min_le_right ..).trans (min_le_right ..)
  have he' : C * (1/2/C) = 1/2 := mul_div_cancel₀ _ hC.ne'
  refine ⟨r,g,η,C,hr,hg,hη,hη',hC,?_⟩
  intro N T _ _ B hp hb
  have hb' := ho N T B hp (hb.weaken h1) 0 (by rw [norm_zero]; exact hu.le)
  have hD (z : Source N T k → ℝ) (hz : ‖z‖ ≤ r) :=
    hd N T B (hb.weaken h3) z (hz.trans h3)
  refine ⟨hb',⟨hb'.right,hr,hη,fun z hz => hs N T B (hb.weaken h2) z (hz.trans h2),
    ?_,?_⟩,?_,hC,hg⟩
  · intro z hz
    exact (hb'.sectionRows.mul ((hD z hz).1.restrict hη') hη.le he.le).mono he'.le
  · intro z hz
    rw [liftMatrix,Matrix.transpose_mul]
    exact (((hD z hz).2.restrict hη').mul hb'.sectionColumns hη.le hC.le).mono
      ((mul_comm ..).trans he').le
  · intro x hx
    apply hard_exact hp hb hr.le hr.le x hx
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 88 * 16^k)).mp h4
    linarith only [hh,hwidth]

end KS.Flat
