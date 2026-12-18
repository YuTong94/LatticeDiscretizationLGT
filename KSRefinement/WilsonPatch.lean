import KSRefinement.SpatialComparison
import KSRefinement.CurvatureEquation
import KSRefinement.SmoothConstraint

/-!
# One finite patch for the Wilson equation in logarithmic coordinates

An input index records a forward step and a backward step, either of
which can be absent. Sampling permits repeated sites on every torus.
The smooth map below uses dimensionless logarithms. Its two endpoint
terms implement the negative backward divergence gauge.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]

abbrev Arm := Option (Fin 2)
abbrev Slot := (Arm × Arm × Fin 2) × Fin 3
abbrev Patch := Slot → ℝ

def dir (N : ℕ) : Arm → Vertex N
  | none => 0
  | some i => axis i

def offset (N : ℕ) (s : Slot) : Vertex N := dir N s.1.1 - dir N s.1.2.1
def channel (s : Slot) : Component := (s.1.2.2,s.2)

def patch (x : Vertex N) : Data N →L[ℝ] Patch :=
  ContinuousLinearMap.pi fun s =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Vertex N => ℝ) (x+offset N s)).comp (ContinuousLinearMap.proj (channel s))

omit [NeZero N] in
theorem patch_apply (x : Vertex N) (f : Data N) (s : Slot) :
    patch x f s = f (channel s) (x+offset N s) := rfl

theorem patch_le (x : Vertex N) (f : Data N) : ‖patch x f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s =>
    (norm_le_pi_norm (f (channel s)) (x+offset N s)).trans (norm_le_pi_norm _ _)

def atLink (a b : Arm) (i : Fin 2) : Patch →L[ℝ] Color :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj ((a,b,i),c)

def link (a b : Arm) (i : Fin 2) (p : Patch) : Quat := rotate (atLink a b i p)

def imag : Quat →L[ℝ] Quat :=
  LinearMap.toContinuousLinearMap
    { toFun := Quaternion.im
      map_add' := Quaternion.im_add
      map_smul' := fun r q => Quaternion.im_smul q r }

def curl (b : Arm) (p : Patch) :=
  imag (link none b 0 p * link (some 0) b 1 p *
    star (link none b 1 p * link (some 1) b 0 p))

def prev (j : Fin 2) (p : Patch) :=
  star (link none (some j) j p) * curl (some j) p * link none (some j) j p

def speed (i : Fin 2) (p : Patch) :=
  if i = 0 then prev 1 p - curl none p else curl none p - prev 0 p

def div (a : Arm) : Patch →L[ℝ] Color :=
  (atLink a (some 0) 0 - atLink a none 0) + (atLink a (some 1) 1 - atLink a none 1)

def total (i : Fin 2) (p : Patch) :=
  (speed i p + embed (div none p)) * link none none i p -
    link none none i p * embed (div (some i) p)

def law (o : Component) (p : Patch) : ℝ :=
  fderiv ℝ (Axial.component o.2) (link none none o.1 p) (total o.1 p)

variable (a b : Arm) (i : Fin 2) (n : ℕ) (o : Component)

@[simp] theorem link_zero : link a b i 0 = 1 := by
  rw [link,map_zero,rotate_zero]
  rfl

@[simp] theorem curl_zero : curl b 0 = 0 := by
  simp only [curl,link_zero,mul_one,star_one]
  rfl

@[simp] theorem prev_zero : prev i 0 = 0 := by simp [prev]
@[simp] theorem speed_zero : speed i 0 = 0 := by simp [speed]
@[simp] theorem total_zero : total i 0 = 0 := by simp [total]
@[simp] theorem law_zero : law o 0 = 0 := by simp [law]

theorem link_smooth : ContDiff ℝ n (link a b i) := by
  have h : ContDiff ℝ n (fun v : Color => (rotate v : Quat)) :=
    contDiff_iff_contDiffAt.mpr (Flat.rotate_smooth n)
  exact h.comp (atLink a b i).contDiff

def conjugate : Quat →L[ℝ] Quat :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r q => by simp only [RingHom.id_apply,Quaternion.star_smul] }

theorem curl_smooth : ContDiff ℝ n (curl b) :=
  imag.contDiff.comp (((link_smooth _ _ _ _).mul (link_smooth _ _ _ _)).mul
    (conjugate.contDiff.comp
      ((link_smooth _ _ _ _).mul (link_smooth _ _ _ _))))

theorem prev_smooth : ContDiff ℝ n (prev i) :=
  ((conjugate.contDiff.comp (link_smooth _ _ _ _)).mul
    (curl_smooth _ _)).mul (link_smooth _ _ _ _)

theorem speed_smooth : ContDiff ℝ n (speed i) := by
  by_cases h : i = 0
  · exact (show speed i = fun p => prev 1 p - curl none p from funext fun _ => ite_eq_left h) ▸
      ((prev_smooth 1 n).sub (curl_smooth none n))
  rw [show speed i = fun p => curl none p - prev 0 p from funext fun _ => ite_eq_right h]
  exact (curl_smooth none n).sub (prev_smooth 0 n)

theorem total_smooth : ContDiff ℝ n (total i) :=
  (((speed_smooth i n).add (embed.contDiff.comp (div none).contDiff)).mul
    (link_smooth _ _ _ _)).sub
      ((link_smooth _ _ _ _).mul (embed.contDiff.comp (div (some i)).contDiff))

theorem law_smooth : ContDiff ℝ n (law o) := by
  have h : ContDiff ℝ n (fderiv ℝ (Axial.component o.2)) :=
    (Axial.component_smooth o.2 (n+1)).fderiv_right (by simp)
  exact (h.comp (link_smooth _ _ _ _)).clm_apply (total_smooth _ _)

end KS.SpatialFlow.Local
