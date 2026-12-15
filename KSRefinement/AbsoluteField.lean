import KSRefinement.ChartTranslation

/-!
# Absolute logarithms of a tree-fixed field on a small patch
-/
noncomputable section
namespace KS.Flat
open Axial Block Cube Grid Wilson Cover Filter Topology Metric
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {x : Source N T k → ℝ} {d : ℝ}

def sampledRef (N T k : ℕ) (B : Links) (i : Fine N T k) :=
  reference (2^k) B (site i.val.1,i.val.2)

def absoluteField (B : Links) (x : Source N T k → ℝ) := recenterLinks (sampledRef N T k B) x

theorem absolute_array (hb : Repeats N T B) (x : Source N T k → ℝ) :
    array (absoluteField B x) = fun e => angle (background N T k B x e) := by
  let Z : Coordinates := fun e => angle (background N T k B x e)
  have hp : Repeats (N*2^k) (T*2^k) (background N T k B x) :=
    realize_period (by positivity) hb (inflate_period _)
  have hu : PeriodicCoords (N*2^k) (T*2^k) Z :=
    fun a b h i => congrArg angle (hp a b h i)
  have ha : Fixed (2^k) (background N T k B x) :=
    realize_fixed (by positivity) (dvd_mul_left ..) (dvd_mul_left ..) _ _
  have hz : TreeZero (2^k) Z := fun e h => (congrArg angle (ha e h)).trans angle_one
  have he : (fun (i : Fine N T k) j => absoluteField B x (i,j)) =
      squeeze (N*2^k) (T*2^k) (2^k) Z := by
    funext i j
    have hi : array x (site i.val.1,i.val.2) = extract i x :=
      congrFun (squeeze_inflate (N := N*2^k) (T := T*2^k) (s := 2^k)
        (fun e l => x (e,l))) i
    simp only [Z,squeeze,background,realize,hi]
    rfl
  unfold array
  rw [he]
  exact inflate_squeeze hu hz

theorem reference_size (hd : 0 ≤ d) (hB : ∀ e, gap (B e) ≤ d) (k : ℕ) (e : Edge) :
    gap (reference (2^k) B e) ≤ d := by
  unfold reference
  split
  · exact hB _
  rwa [gap_one]

theorem absolute_size (hB : ∀ e, gap (B e) ≤ d) (hx : ‖x‖ ≤ d) :
    ‖absoluteField B x‖ ≤ 4*coordCost*d :=
  recenter_bound (fun _ => reference_size ((norm_nonneg _).trans hx) hB k _) hx

theorem background_gap (hB : ∀ e, gap (B e) ≤ d) (x : Source N T k → ℝ) (e : Edge) :
    gap (background N T k B x e) ≤ 3*‖x‖ + d := by
  have hd := (norm_nonneg _).trans (hB e)
  exact (gap_mul _ _).trans (add_le_add ((rotate_gap _).trans
    (mul_le_mul_of_nonneg_left (array_bound x e) (by norm_num))) (reference_size hd hB k _))

theorem absolute_background (hb : Repeats N T B) (hB : ∀ e, gap (B e) ≤ d)
    (hx : 3*‖x‖ + d < Chart.width/4) :
    background N T k 1 (absoluteField B x) = background N T k B x := by
  funext e
  rw [background,realize,reference_one,Pi.one_apply,mul_one,absolute_array hb]
  exact rotate_angle ((background_gap hB x e).trans_lt hx)

theorem absolute_energy {S : Schedule} (A : Interaction S) (m : ℕ) (hb : Repeats N T B)
    (hB : ∀ e, gap (B e) ≤ d) (hx : 3*‖x‖ + d < Chart.width/4) :
    freeEnergy A m 0 B =ᶠ[𝓝 x] freeEnergy A m 0 1 ∘ absoluteField B := by
  have hc : Continuous (fun y : Source N T k → ℝ => 3*‖y‖+d) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  simp only [freeEnergy,Function.comp_apply,absolute_background hb hB hy]

end KS.Flat
