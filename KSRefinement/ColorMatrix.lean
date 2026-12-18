import KSRefinement.ScalarConstraint

/-!
# Three-color matrices and their action on each channel

Coordinates are real scalars indexed first by the geometric bond or
plaquette and then by a generator of the Lie algebra.
-/
noncomputable section
namespace KS.Flat
open Stencil Decay Finset
open scoped Matrix Classical

abbrev Colored (I : Type) := I × Fin 3
def channel {I : Type} (x : Colored I → ℝ) (c : Fin 3) (i : I) := x (i,c)

variable {I J : Type} {F : (I → ℝ) → J → ℝ}

def channels (F : (I → ℝ) → J → ℝ) (x : Colored I → ℝ) (j : Colored J) :=
  F (channel x j.2) j.1

theorem channel_rows (h : Rows F) : Rows (channels F) :=
  fun j => (h j.1).plug (u := fun x => channel x j.2) (fun i => Form.read (i,j.2))

theorem channel_ch (F : (I → ℝ) → J → ℝ) (x : Colored I → ℝ) (c : Fin 3) :
    channel (channels F x) c = F (channel x c) := rfl

theorem channel_ext {x y : Colored I → ℝ} (h : ∀ c, channel x c = channel y c) : x = y :=
  funext fun i => congrFun (h i.2) i.1

variable [Fintype I]

theorem mass_channels (x : Colored I → ℝ) :
    mass x = ∑ c, mass (channel x c) := by
  unfold mass Colored
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

variable [DecidableEq I]

def asMatrix (h : Rows F) : Matrix (Colored J) (Colored I) ℝ :=
  LinearMap.toMatrix' (channel_rows h).linear

theorem matrix_action (h : Rows F) (x : Colored I → ℝ) :
    asMatrix h *ᵥ x = channels F x := by
  rw [← Matrix.mulVecLin_apply,asMatrix,LinearMap.mulVecLin_toMatrix']
  rfl

theorem matrix_channel (h : Rows F) (x : Colored I → ℝ) (c : Fin 3) :
    channel (asMatrix h *ᵥ x) c = F (channel x c) := by
  rw [matrix_action]
  rfl

variable [Fintype J]

omit [DecidableEq I] in
theorem channels_bound (D : ℝ) (h : ∀ x, mass (F x) ≤ D * mass x)
    (x : Colored I → ℝ) : mass (channels F x) ≤ D * mass x := by
  rw [mass_channels,mass_channels x,mul_sum]
  exact sum_le_sum fun c _ => h (channel x c)

theorem matrix_bound (hf : Rows F) (D : ℝ) (h : ∀ x, mass (F x) ≤ D * mass x)
    (x : Colored I → ℝ) : mass (asMatrix hf *ᵥ x) ≤ D * mass x := by
  rw [matrix_action]
  exact channels_bound D h x

omit [Fintype J] in
theorem matrix_kernel {K : Type} [Fintype K] {G : (I → ℝ) → K → ℝ} (hf : Rows F)
    (hg : Rows G) (D : ℝ) (h : ∀ x, F x = 0 → mass x ≤ D * mass (G x))
    (x : Colored I → ℝ) (hx : asMatrix hf *ᵥ x = 0) :
    mass x ≤ D * mass (asMatrix hg *ᵥ x) := by
  rw [mass_channels,mass_channels (asMatrix hg *ᵥ x),mul_sum]
  apply sum_le_sum
  intro c _
  rw [matrix_channel]
  apply h
  rw [← matrix_channel hf,hx]
  rfl

theorem matrix_right [DecidableEq J] {G : (J → ℝ) → I → ℝ}
    (hf : Rows F) (hg : Rows G) (h : ∀ y, F (G y) = y) :
    asMatrix hf * asMatrix hg = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  apply channel_ext
  intro c
  rw [matrix_channel,matrix_channel,h]

end KS.Flat
